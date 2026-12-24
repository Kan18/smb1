import Smb.Level.Surface.WideLeg

/-!
# The pole's tiles are only where the pole is

`Only tiles cells r`: in the block buffer (`$0500` to `$069F`) the tiles of the list `tiles` stand in the cells of the list `cells` only. For any area it is read off its memory
condition (`Area.only`); a level gives the two lists. 1-1's surface behind the exit pipe: `$24`, `$25`, and column 6 of the first half (`poleCells`).

* `Poles`: that, in the form with bits. `Entry.poles`: it holds in every state of `last`, so also of `walk`, `near`, `late` (`widen`), whatever he does and wherever he is.
* `OnMap`: the area `last`, and nothing has happened to the star flag. `on_map_kept : CarriedOn` of it: from the exit pipe on every tick keeps it, but for those that start with him in a
  pipe, on the walk to the castle, or dying. It gives `Poles` (`OnMap.poles`). `Poles` alone is not carried from tick to tick: it says nothing of what the loader or a block does next.
* `poles_walk`: the ticks of the walk to the castle keep it as well.

The bound is `$069F` and not `$06CF`: behind the block buffer is the loader's own column (`$06A1` to `$06AD`), which holds the pole while it is being drawn.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

/-! ## For any level -/

/-- In the block buffer the tiles `tiles` are in the cells `cells` only. -/
def Only (tiles : List UInt8) (cells : List UInt16) (r : Ram) : Prop := ∀ a, 0x500 ≤ a → a < 0x6A0 → r a ∈ tiles → a ∈ cells

/-- The area allows them nowhere else. -/
def onlyOk (A : Area) (tiles : List UInt8) (cells : List UInt16) : Bool :=
  (List.range 0x1A0).all fun i => cells.contains (0x500 + i).toUInt16 || tiles.all fun t => !(gAt A.G (0x500 + i).toUInt16).mem t

theorem Area.only {A : Area} {tiles : List UInt8} {cells : List UInt16} (h : onlyOk A tiles cells = true) {r : Ram} (m : A.Mem r) : Only tiles cells r := by
  intro a lo hi t
  have lo := UInt16.le_iff_toNat_le.1 lo
  have hi := UInt16.lt_iff_toNat_lt.1 hi
  simp only [show (0x500 : UInt16).toNat = 0x500 from rfl, show (0x6A0 : UInt16).toNat = 0x6A0 from rfl] at lo hi
  have k := List.all_eq_true.1 h (a.toNat - 0x500) (List.mem_range.2 (by omega))
  rw [show 0x500 + (a.toNat - 0x500) = a.toNat by omega, show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, Bool.or_eq_true] at k
  refine k.elim (fun k => by simpa using k) fun k => ?_
  have := List.all_eq_true.1 k _ t
  rw [m.glob a] at this; cases this

/-! ## 1-1 -/

def poleTiles : List UInt8 := [0x24, 0x25]
/-- Column 6 of the first half: column 198 of the level. -/
def poleCells : List UInt16 := (List.range 13).map fun k => (0x506 + 16 * k).toUInt16

theorem last_only : onlyOk last poleTiles poleCells = true := by native_decide

/-- **The pole's tiles are in column 6 of the first half only.** -/
def Poles (r : Ram) : Prop := ∀ a, 0x500 ≤ a → a < 0x6A0 → r a = 0x24 ∨ r a = 0x25 → a < 0x5D0 ∧ a &&& 0xF = 6

theorem Poles.of_only {r : Ram} (h : Only poleTiles poleCells r) : Poles r := by
  intro a lo hi t
  have m := h a lo hi (by simpa [poleTiles] using t)
  have k : (poleCells.all fun a => decide (a < 0x5D0 ∧ a &&& 0xF = 6)) = true := by native_decide
  simpa using List.all_eq_true.1 k a m

theorem last_poles {r : Ram} (m : last.Mem r) : Poles r := .of_only (Area.only last_only m)

variable {c c' : Plan.Core} {q : Nat}

/-- **In every state of the surface behind the exit pipe**, whatever `$0E` is: nothing else is asked. -/
theorem _root_.Smb.Level.Entry.poles (e : Entry last.Between c) : Poles c.p.ram := last_poles e.ram.mem
theorem near_poles (e : Entry near.Between c) : Poles c.p.ram := (e.widen near_last_area).poles
theorem walk_poles (e : Entry walk.Between c) : Poles c.p.ram := near_poles (e.widen walk_near)
theorem Wide.Clocks.poles {a L U : Nat} (h : Wide.Clocks a L U q c) : Poles c.p.ram := h.entry.poles
theorem Wide.LateWide.poles {X : Cls} (h : Wide.LateWide X q c) : Poles c.p.ram := near_poles h.entry

/-! ## Carried -/

/-- What is carried: he is in the area, and `$746` = 0 with the enemy slots as they are before the castle. -/
structure OnMap (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  untouched : Untouched c.p.ram

theorem OnMap.poles (h : OnMap c) : Poles c.p.ram := h.entry.poles

theorem risen_slots : (allSlots.all fun j => (gAt Smb.Bound.Sweep.Rise.arrival.g (idOf j)).sub (tame j)) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.on_map (h : Risen c) : OnMap c :=
  ⟨(h.entry.widen walk_near).widen near_last_area, h.timer.1, by simpa [VS.mem] using VS.sub_sound walk_task (h.entry.ram.mem.glob 0x746),
    .inl fun j => VS.sub_sound (List.all_eq_true.1 risen_slots j (List.mem_finRange j)) (h.fits.glob _)⟩

/-- **One tick**, at any size, hurt, growing, on the pole or in normal control, wherever he is. What he does behind it does not matter: he may be dying or in a pipe there. -/
theorem OnMap.next (h : OnMap c) (e : ¬ Leaves c.p.ram) (t : Tick oneOne c 1 c') : OnMap c' := by
  unfold Leaves at e
  have e3 : c.p.ram 0x0E ≠ 3 := fun k => e (.inl k)
  have e5 : c.p.ram 0x0E ≠ 5 := fun k => e (.inr (.inl k))
  have e6 : c.p.ram 0x0E ≠ 6 := fun k => e (.inr (.inr k))
  have g : (VS.set [4, 8, 9, 0xA, 0xB, 0xC]).mem (c.p.ram 0x0E) = true := by
    simpa [h.entry.ram.mem.glob 0x0E, e3, e5, e6] using List.all_eq_true.1 last_engine _ (Play.mem_allBytes (c.p.ram 0x0E))
  obtain ⟨_, x⟩ := (roam_frame h.entry (.cons g (.cons (by simp [VS.mem, h.untouched.task]) .nil))).2 1 c' t
  have b := x.ram.1
  exact ⟨{ x with ram := b }, Area.untouched_next last_fits h.entry h.untouched (fun k => k.elim e5 e6) t b.mem.base.2.1⟩

/-- **It is carried from the exit pipe on**, and `OnMap.poles` reads the fact off it. -/
theorem on_map_kept : CarriedOn fun _ c => OnMap c := ⟨fun _ _ h => h.on_map, fun h e t => h.next (Gone.leaves e) t⟩

/-- The same with the fact written out. -/
theorem poles_kept : CarriedOn fun _ c => OnMap c ∧ Poles c.p.ram :=
  ⟨fun _ _ h => ⟨h.on_map, h.on_map.poles⟩, fun h e t => ⟨h.1.next (Gone.leaves e) t, (h.1.next (Gone.leaves e) t).poles⟩⟩

/-- A tick of the walk to the castle, `$746` at most 4, keeps it as well. -/
theorem poles_walk (h : Entry last.Between c) (s : Fit stWalk c.p.ram) {n : Nat} (t : Tick oneOne c n c') : Poles c'.p.ram :=
  last_poles ((walk_frame h s).2 n c' t).2.ram.1.mem

#print axioms last_poles
#print axioms on_map_kept
#print axioms poles_walk
end Smb.Level.Surface
