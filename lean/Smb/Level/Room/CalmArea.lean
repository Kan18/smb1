import Smb.Level.Play.Clock
import Smb.Level.Play.Route
import Smb.Level.Play.EarlyWalk
import Smb.Level.Room.WalkTable
import Smb.Level.Room.Load

/-!
# The bonus room while nothing but Mario moves: the area and the cuts of a frame

`tidy` is `openRoom` with what the game timer needs: digits 0 to 9, and relation 7, the amounts to add at `$134` to `$138` are 0. `calm` is `tidy`
with the cells of `calmCells` at 0: no block is bumped (`$26`, `$27`) or waits to be put back into the block buffer (`$3EC`, `$3ED`), and no
coin or hammer flies (`$30` to `$32`). `openRoom` itself has no enemies and an idle loader. Size, status, player and the fireballs' slots
`$24`, `$25` are as wide as in `openRoom`.

Why `$3EC`, `$3ED`: `BlockObjMT_Updater` (`$BED4`) writes a bumped block's tile back into the block buffer if its flag is set. It is the only
code behind Mario's own routine that can write the buffer in this room.

The abstract collision can bump a brick, so no plain frame check keeps `calm`. A frame is checked in two halves with a cut around his
routine, `$B0E9` to `$B15D`; that the walk keeps `calmCells` has to come from `room_walked`.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-! ## The area -/

def clearRow : Tie := { cs := addends, vals := [addends.map fun _ => VS.set [0]], buf := false }
/-- The same for the solver. -/
def clearText : String := s!"rel {openRoom.rels.size} 134=0 135=0 136=0 137=0 138=0\n"
def tenCells : Cells := digitSets tenSet tenSet tenSet

def tidy : Area := { openRoom with text := openRoom.text ++ clearText, G := paint openRoom.G tenCells, rels := openRoom.rels.push clearRow }

def calmCells : Cells := ([0x26, 0x27, 0x30, 0x31, 0x32, 0x3EC, 0x3ED] : List UInt16).map fun a => (a, .set [0])

def calm : Area := { tidy with G := paint tidy.G calmCells }

theorem tidy_limits : tidy.limitsOk = true := by native_decide
theorem calm_limits : calm.limitsOk = true := by native_decide
theorem tidy_spec : tidy.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem calm_spec : calm.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem calm_ext : calm.ext.size = 0 := by native_decide

theorem clear_row (r : Ram) : RelOk clearRow r ↔ Clear r :=
  clear_iff (t := clearRow) (by native_decide) r

theorem painted {A : Area} {l : Cells} {r : Ram} (m : A.Mem r) (cells : ∀ d ∈ l, d.2.mem (r d.1) = true) : Area.Mem { A with G := paint A.G l } r :=
  ⟨m.base, fun a => paint_mem (g := A.G) (fun _ ht => cells _ ht) fun _ => m.glob a, m.rel⟩

theorem unpainted {A : Area} {l : Cells} {r : Ram} (m : Area.Mem { A with G := paint A.G l } r) (g : ∀ a, (gAt A.G a).mem (r a) = true) : A.Mem r :=
  ⟨m.base, g, m.rel⟩

/-- An area with one more relation. -/
theorem with_row {A : Area} {s : String} {t : Tie} {r : Ram} (m : A.Mem r) (h : RelOk t r) : Area.Mem { A with text := s, rels := A.rels.push t } r := by
  refine ⟨m.base, m.glob, fun n hn => ?_⟩
  have size : (A.rels.push t).size = A.rels.size + 1 := Array.size_push ..
  have hn : n < A.rels.size + 1 := size ▸ hn
  show RelOk (A.rels.push t)[n]! r
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with lt | rfl
  · rw [getElem!_pos _ n (by rw [size]; omega), Array.getElem_push_lt lt, ← getElem!_pos A.rels n lt]; exact m.rel n lt
  · rw [getElem!_pos _ _ (by rw [size]; omega), Array.getElem_push_eq]; exact h

section
attribute [local irreducible] paint openRoom

theorem ten_cells {r : Ram} (d : Decimal r) : ∀ x ∈ tenCells, x.2.mem (r x.1) = true := by
  intro x hx
  simp only [tenCells, digitSets, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ten_mem.2 d.hundreds
  · exact ten_mem.2 d.tens
  · exact ten_mem.2 d.ones

/-- What `tidy` says beyond `openRoom`. -/
theorem tidy_of {r : Ram} (m : openRoom.Mem r) (d : Decimal r) (z : Clear r) : tidy.Mem r :=
  with_row (painted m (ten_cells d)) ((clear_row r).2 z)
end

theorem zero_cells {r : Ram} (z : ∀ d ∈ calmCells, r d.1 = 0) : ∀ d ∈ calmCells, d.2.mem (r d.1) = true := by
  intro d hd
  have e := z d hd
  simp only [calmCells, List.mem_map] at hd
  obtain ⟨a, _, rfl⟩ := hd
  simp only at e
  simp [VS.mem, e]

section
attribute [local irreducible] paint tidy
/-- What `calm` says beyond `tidy`. -/
theorem calm_of {r : Ram} (m : tidy.Mem r) (z : ∀ d ∈ calmCells, r d.1 = 0) : calm.Mem r := painted m (zero_cells z)
end

private theorem calm_sets : (calmCells ++ tenCells).all (fun d => (gAt calm.G d.1).sub d.2) = true := by native_decide
private theorem calm_in_tidy : ((List.range 0x800).all fun a => (gAt calm.G a.toUInt16).sub (gAt tidy.G a.toUInt16)) = true := by native_decide
private theorem tidy_size : tidy.G.size ≤ 0x800 := by native_decide
private theorem calm_row : clearTie calm.rels[7]! = true ∧ 7 < calm.rels.size := by native_decide

theorem calm_zero {r : Ram} (m : calm.Mem r) : ∀ d ∈ calmCells, r d.1 = 0 := by
  intro d hd
  have k := VS.sub_sound (List.all_eq_true.1 calm_sets d (List.mem_append_left _ hd)) (m.glob d.1)
  simp only [calmCells, List.mem_map] at hd
  obtain ⟨a, _, rfl⟩ := hd
  simpa [VS.mem] using k

theorem calm_digits {r : Ram} (m : calm.Mem r) : Decimal r := by
  have k {a : UInt16} (h : (a, tenSet) ∈ tenCells) : r a ≤ 9 :=
    ten_mem.1 (VS.sub_sound (List.all_eq_true.1 calm_sets (a, tenSet) (List.mem_append_right _ h)) (m.glob a))
  exact ⟨k (by simp [tenCells, digitSets]), k (by simp [tenCells, digitSets]), k (by simp [tenCells, digitSets])⟩

theorem calm_clear (r : Ram) (m : calm.Mem r) : Clear r := (clear_iff calm_row.1 r).1 (m.rel 7 calm_row.2)

section
attribute [local irreducible] calm tidy
theorem calm_tidy_glob {r : Ram} (g : ∀ a, (gAt calm.G a).mem (r a) = true) (a : UInt16) : (gAt tidy.G a).mem (r a) = true := by
  by_cases h : a < 0x800
  · have k := List.all_eq_true.1 calm_in_tidy a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 h))
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at k
    exact VS.sub_sound k (g a)
  · rw [gAt_out tidy_size h]; rfl
end

section
attribute [local irreducible] paint tidy
theorem calm_tidy {r : Ram} (m : calm.Mem r) : tidy.Mem r := unpainted (A := tidy) (l := calmCells) m (calm_tidy_glob m.glob)
end

/-! ## The start of play fits it -/

private theorem start_zero : (calmCells ++ addends.map fun a => (a, VS.set [0])).all (fun d => (gAt RoomLoad.arrival.g d.1).sub (.set [0])) = true := by
  native_decide
private theorem start_ten : ([0x7F8, 0x7FA] : List UInt16).all (fun a => (gAt RoomLoad.arrival.g a).sub tenSet) = true := by native_decide

section
attribute [local irreducible] calm tidy openRoom
/-- **The first control in the room fits `calm`**, whoever plays, whatever his size and status. The load's masks do not say that the second digit
of the game timer is at most 9, so that has to come from before the load. -/
theorem RoomStart.entry_calm {c : Plan.Core} (h : RoomStart c) (tens : c.p.ram 0x7F9 ≤ 9) : Entry calm.Between c := by
  have e := h.entry
  have z {a : UInt16} (ha : (a, VS.set [0]) ∈ calmCells ++ addends.map fun a => (a, VS.set [0])) : c.p.ram a = 0 := by
    simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 start_zero _ ha) (h.fits.glob a)
  have t {a : UInt16} (ha : a ∈ ([0x7F8, 0x7FA] : List UInt16)) : c.p.ram a ≤ 9 :=
    ten_mem.1 (VS.sub_sound (List.all_eq_true.1 start_ten a ha) (h.fits.glob a))
  have m := calm_of (tidy_of e.ram.mem ⟨t (by simp), tens, t (by simp)⟩ fun a ha => z (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩)))
    fun d hd => by
      have hd' := hd
      simp only [calmCells, List.mem_map] at hd
      obtain ⟨a, _, rfl⟩ := hd
      exact z (List.mem_append_left _ hd')
  exact { e with ram := ⟨m, e.ram.two, e.ram.decimal⟩ }
end

/-! ## A frame -/

/-- His cells: place, speed, state, timers, limits, size, status and player. -/
def hisCells : List UInt16 := [0x6D, 0x86, 0x400, 0x57, 0x705, 0x700, 0x701, 0x702, 0x704, 0x33, 0x45, 0x1D, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x708,
  0x706, 0x490, 0x783, 0x784, 0xB5, 0x703, 0x714, 0x754, 0x753, 0x756, 0x0A]
def bufferCells : List UInt16 := (List.range 0x1A0).map fun i => (0x500 + i).toUInt16
/-- What is asked at the pause test and at the enemies, the game timer, and the cells `Controls` reads. -/
def stateCells : List UInt16 := [0x0E, 0x747, 0x70B, 0x746, 0x759, 0x762, 0x70E, 0x716]
def clockCells : List UInt16 := [0x787, 0x7F8, 0x7F9, 0x7FA]

/-- Between the cuts of a frame all of them stay. -/
def followed : Follow := { held := hisCells ++ bufferCells ++ stateCells ++ clockCells }
/-- In front of his routine also the buttons that count as held (`$0D`). -/
def followedHead : Follow := { held := followed.held ++ [0x0D] }

/-- What is asked of a frame besides `calm`: normal control, he is on the screen, and 100 or more are left on the timer. `$787` may be 0. -/
def calmState : Cells := [(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0]), (0xB5, .set [1]), (0x7F8, nine)]

/-- At the enemies, `$AEF6`. -/
def lastCalm : List Box := [{ extEntry 0xAEF6 0xF9 with cells := [(0x0E, .set [8]), (0xB5, .set [1]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81]),
  (0x340, .set [0]), (0x70B, .set [0]), (0x747, .set [0]), (0x773, .set [0, 6]), (0x7F8, nine)] }]

/-- His routine as a cut, `$B0E9` to `$B15D`. What it says of the cells behind the walk is what `room_walked` gives. -/
def walkCut (g : Global) : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF7 && b.p.sub (.set flags) && low b && (known g b 0x0E).sub (.set [8]) && (known g b 0x340).sub (.set [0]) &&
    (frameS 0xF7).all fun e => (known g b e.1).sub (.set [e.2])
  after b := [pastBox b 0xB15D (moveRanges ++ hitRanges) [(0x0E, .set [8]), (0xB5, .set [1])]]

/-- The first half: the pause test, then a paused frame ends, or the timers go down and his routine runs. -/
def headCuts : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut calm.G, followedHead), (.gate, timersCut, followedHead), (.must, walkCut calm.G, followed)]

def calmHeadHints : String := frameHints ++ "track 776\nsplitcr 776 80f0 8178\n"
def calmTailHints : String := frameHints ++ "track 787\n"
/-- For the collision in `tidy`: relation 7 is split where a routine may give a coin. -/
def tidyHints : String := frameHints ++ "forkrel 84c3 7\nforkrel bbfe 7\nforkterm bbfe 5\nforkrel c047 7\nforkrel b855 7\npin 134 139\ntrack 134 139\n"

#print axioms RoomStart.entry_calm
end Smb.Level.Room
