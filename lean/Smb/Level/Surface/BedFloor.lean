import Smb.Level.Surface.BedArea
import Smb.Level.Surface.DueDry
import Smb.Level.Surface.MapEnds

/-!
# The floor in the block buffer: `Bedded`, which makes `bedWalk`, `bedNear` of `dryWalk`, `dryNear`

Row 11 of the block buffer (`$05B0` to `$05BF`, `$0680` to `$068F`) is floor, but for the columns from 184 on that the loader has not drawn yet.

* `Risen.bedded`: it holds when he comes out of the exit pipe.
* `Bedded.early`, `Bedded.drawn`, `Bedded.all`: what it says of the cells.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

namespace Bed
/-- The bounds that the floor adds. -/
def extra : Cells := early.map (fun a => (a.toUInt16, .set [0x54])) ++ later.map (fun a => (a.toUInt16, .set [0, 0x54])) ++
  [(0x3E4, .set (hitRows.map Nat.toUInt8)), (0x3E5, .set (hitRows.map Nat.toUInt8))]
/-- The states of the loader, each with the cells of row 11 that it leaves behind. -/
def stateOf (i : Nat) : Cells := (rowOf i).foldl (init := []) fun l d => Cells.set l d.1.toUInt16 (.set (d.2.map Nat.toUInt8))
def states : List Cells := ((List.range 34).map stateOf).reverse
end Bed

/-- **The floor is there**, as far as the loader has come, and a block that was hit is not in it. -/
def Bedded (r : Ram) : Prop := Map.Known Bed.extra r ∧ ∃ l ∈ Bed.states, Map.Known l r

namespace Bed
/-- What `extra` says of the cell `a`. -/
def more (a : UInt16) : VS := ((extra.find? (·.1 == a)).map (·.2)).getD .top
/-- The values that `u` and `v` both allow are allowed by `w`. -/
def meets (u v w : VS) : Bool := match v with
  | .top => u.sub w
  | .set l => l.all fun x => !u.mem x || w.mem x

theorem meets_mem {u v w : VS} (h : meets u v w = true) {x : UInt8} (a : u.mem x = true) (b : v.mem x = true) : w.mem x = true := by
  cases v with
  | top => exact VS.sub_sound h a
  | set l =>
    have := List.all_eq_true.1 h x (by simpa [VS.mem] using b)
    simpa [a] using this

deriving instance DecidableEq for VS
deriving instance DecidableEq for Tie

/-- `B` is `D` with the floor. -/
def bedOk (D B : Area) : Bool :=
  decide (D.G.size ≤ 0x800) && decide (B.G.size ≤ 0x800) && (D.world == B.world && D.level == B.level) &&
  decide (B.rels.size = D.rels.size + 1) && ((List.range D.rels.size).all fun n => decide (B.rels[n]! = D.rels[n]!)) &&
  (!(B.rels[D.rels.size]!).buf && decide ((B.rels[D.rels.size]!).rows = states)) &&
  ((List.range 0x800).all fun i => (gAt B.G i.toUInt16).sub (gAt D.G i.toUInt16) && (gAt B.G i.toUInt16).sub (more i.toUInt16) &&
    meets (gAt D.G i.toUInt16) (more i.toUInt16) (gAt B.G i.toUInt16)) &&
  extra.all fun d => decide (more d.1 = d.2 ∧ d.1.toNat < 0x800)

theorem more_mem {r : Ram} (h : Map.Known extra r) (a : UInt16) : (more a).mem (r a) = true := by
  unfold more
  cases e : extra.find? (·.1 == a) with
  | none => rfl
  | some d =>
    have m := List.mem_of_find?_eq_some e
    have k : d.1 = a := by simpa using List.find?_some e
    simpa [k] using h d m

theorem bed_mem {D B : Area} (h : bedOk D B = true) {r : Ram} : B.Mem r ↔ D.Mem r ∧ Bedded r := by
  simp only [bedOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, hb, h7⟩, h8⟩, h9⟩ := h
  have k (a : UInt16) (l : a.toNat < 0x800) := h8 a.toNat l
  simp only [show ∀ a : UInt16, a.toNat.toUInt16 = a from fun a => UInt16.ofNat_toNat] at k
  constructor
  · refine fun m => ⟨⟨by have := m.base; unfold Area.Base at this ⊢; rwa [h3, h4], fun a => ?_, fun n hn => by rw [← h6 n hn]; exact m.rel n (by omega)⟩, fun d hd => ?_, ?_⟩
    · by_cases l : a.toNat < 0x800
      · exact VS.sub_sound (k a l).1.1 (m.glob a)
      · rw [Due.beyond h1 (Nat.le_of_not_lt l)]; rfl
    · obtain ⟨e, l⟩ := h9 d hd
      have := VS.sub_sound (k d.1 l).1.2 (m.glob d.1)
      rwa [e] at this
    · obtain ⟨⟨l, hl, hm⟩, _⟩ := m.rel D.rels.size (by omega)
      exact ⟨l, h7 ▸ hl, hm⟩
  · refine fun ⟨m, d, l, hl, hm⟩ => ⟨by have := m.base; unfold Area.Base at this ⊢; rwa [← h3, ← h4], fun a => ?_, fun n hn => ?_⟩
    · by_cases l : a.toNat < 0x800
      · exact meets_mem (k a l).2 (m.glob a) (more_mem d a)
      · rw [Due.beyond h2 (Nat.le_of_not_lt l)]; rfl
    · by_cases e : n < D.rels.size
      · rw [h6 n e]; exact m.rel n e
      · obtain rfl : n = D.rels.size := by omega
        exact ⟨⟨l, h7 ▸ hl, hm⟩, fun b => by rw [hb] at b; cases b⟩

set_option maxRecDepth 100000 in
theorem bed_walk : bedOk Due.dryWalk bedWalk = true := by native_decide
set_option maxRecDepth 100000 in
theorem bed_near : bedOk Due.dryNear bedNear = true := by native_decide

theorem bed_entry {D B : Area} (h : bedOk D B = true) {c : Plan.Core} (e : Entry D.Between c) (d : Bedded c.p.ram) : Entry B.Between c :=
  { e with ram := ⟨(bed_mem h).2 ⟨e.ram.mem, d⟩, e.ram.two, e.ram.decimal⟩ }

theorem risen_extra : (extra.all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
theorem risen_state : ((stateOf 0).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide

/-- A state tells the cells of row 11 up to the column that comes next, and the last two all of them. -/
theorem states_tell : ((List.range 34).all fun i => (List.range 8).all fun m => decide (i < 32) && !there i m ||
    Map.tells (stateOf i) ((0x688 + m).toUInt16, .set [0x54])) = true := by native_decide
/-- The first 32 states tell the loader's place. -/
theorem states_place : ((List.range 32).all fun i => Map.tells (stateOf i) (0x71F, .set [((8 - i % 8) % 8).toUInt8]) && Map.tells (stateOf i) (0x725, .set [0x0B]) &&
    Map.tells (stateOf i) (0x726, .set [(8 + i / 4).toUInt8])) = true := by native_decide
end Bed

theorem _root_.Smb.Level.Room.Risen.bedded {c : Plan.Core} (h : Risen c) : Bedded c.p.ram :=
  ⟨fun d hd => VS.sub_sound (List.all_eq_true.1 Bed.risen_extra d hd) (h.fits.glob _),
    Bed.stateOf 0, List.mem_reverse.2 (List.mem_map.2 ⟨0, by decide, rfl⟩), fun d hd => VS.sub_sound (List.all_eq_true.1 Bed.risen_state d hd) (h.fits.glob _)⟩

variable {r : Ram}

theorem early_extra : (Bed.early.all fun a => Map.tells Bed.extra (a.toUInt16, .set [0x54])) = true := by native_decide

/-- The columns that are drawn when he comes out: 160 to 183, or behind them 192 to 215. -/
theorem Bedded.early (h : Bedded r) {a : Nat} (ha : a ∈ Bed.early) : r a.toUInt16 = 0x54 := by
  have := List.all_eq_true.1 early_extra a ha
  simpa [VS.mem] using Map.tells_mem this h.1

/-- **The floor of column `184 + m` is drawn**, if it starts less than 353 pixels right of the screen's left edge. -/
theorem Bedded.drawn (h : Bedded r) (g : Keel 0 r) {m : Nat} (hm : m < 8) (s : 16 * (184 + m) < Scroll.screen r + 353) : r (0x688 + m).toUInt16 = 0x54 := by
  obtain ⟨_, l, hl, k⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
  have t := List.all_eq_true.1 (List.all_eq_true.1 Bed.states_tell i hi) m (List.mem_range.2 hm)
  rw [Bool.or_eq_true] at t
  refine t.elim (fun t => ?_) fun t => by simpa [VS.mem] using Map.tells_mem t k
  exfalso
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bed.there, decide_eq_false_iff_not] at t
  obtain ⟨hi, n⟩ := t
  have p := List.all_eq_true.1 Bed.states_place i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true] at p
  have p1 : r 0x71F = ((8 - i % 8) % 8).toUInt8 := by simpa [VS.mem] using Map.tells_mem p.1.1 k
  have p2 : r 0x725 = 0x0B := by simpa [VS.mem] using Map.tells_mem p.1.2 k
  have p3 : r 0x726 = (8 + i / 4).toUInt8 := by simpa [VS.mem] using Map.tells_mem p.2 k
  have q1 : (r 0x71F).toNat = (8 - i % 8) % 8 := by rw [p1]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have q3 : (r 0x726).toNat = 8 + i / 4 := by rw [p3]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have a := g.gap
  have c := g.count
  unfold ahead at a
  rw [rest_eq] at a
  unfold Smb.Sum.column at a
  rw [p2, q3, show (0x0B : UInt8).toNat = 11 from rfl] at a
  rw [q1] at a c
  split at c <;> split at a <;> (try split at a) <;> omega

/-- **All 32 columns of row 11 are floor** once the screen is at pixel 2704. -/
theorem Bedded.all (h : Bedded r) (g : Keel 0 r) (s : 2704 ≤ Scroll.screen r) {m : Nat} (hm : m < 32) :
    r (if m < 16 then 0x5B0 + m else 0x670 + m).toUInt16 = 0x54 := by
  by_cases e : m < 24
  · exact h.early (by simp only [Bed.early, List.mem_append, List.mem_map, List.mem_range]
                      by_cases l : m < 16
                      · exact .inl ⟨m, l, by simp [l]⟩
                      · exact .inr ⟨m - 16, by omega, by simp only [l, ite_false]; omega⟩)
  · have := h.drawn g (m := m - 24) (by omega) (by omega)
    rw [ite_eq_right (by omega), show 0x670 + m = 0x688 + (m - 24) by omega]; exact this

#print axioms Risen.bedded
#print axioms Bedded.drawn
#print axioms Bedded.all
#print axioms Bed.bed_mem

end Smb.Level.Surface
