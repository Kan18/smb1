import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.BedCellsRun
import Smb.Level.Surface.UnitFrame

/-!
# Rows 0 to 7 by the pole: `Opened`

* `Opened r`: the sheet of `openSoon` or that of `openLast`. `Risen.opened`: it holds at the exit pipe.
* `Opened.clear`: rows 0 to 7 of columns 192 to 199 are empty but for the pole (and rows 0 and 7 of column 192), at any time. Column 200 is not in it: `$0578` is also the brick of column 168.
* `Openly r`: the sheet of `openLast`, and the loader at most 384 pixels ahead. `Opened.late`: from pixel 2880 of the screen on. `Openly.base`: `Base`.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)

/-- **What is known of the block buffer from the exit pipe on.** -/
def Opened (r : Ram) : Prop := Open.soonSheet.Holds r ∨ Open.lastSheet.Holds r

/-- **The same once the loader is behind the pole.** -/
structure Openly (r : Ram) : Prop where
  sheet : Open.lastSheet.Holds r
  lead : Lead 384 r

variable {r : Ram}

namespace Open
set_option maxRecDepth 100000 in
theorem sheet_soon : Bed.sheetOk last openSoon soonSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem sheet_last : Bed.sheetOk last openLast lastSheet = true := by native_decide
theorem risen_sheet : ((soonSheet.stateOf 0 ++ soonSheet.extra).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
theorem soon_last : ((List.range 85).all fun i => decide (i < 73) || Bed.turns (fun _ => .top) soonSheet lastSheet i) = true := by native_decide
theorem soon_placed : (soonSheet.calls.all (Bed.placed soonSheet)) = true := by native_decide
theorem last_placed : (lastSheet.calls.all (Bed.placed lastSheet)) = true := by native_decide

/-- Columns 193 to 199 of row `q`. -/
def cleared : List UInt16 := (List.range 8).flatMap fun q => (List.range 7).map fun m => (0x501 + 16 * q + m).toUInt16
theorem clear_ok : (cleared.all fun a => let s : VS := if a &&& 0xF == 6 then .set [0, 0x24, 0x25] else .set [0]
    Map.tells soonSheet.extra (a, s) && Map.tells lastSheet.extra (a, s)) = true := by native_decide
theorem base_ok : ((List.range 0x800).all fun a => !footing a.toUInt16 ||
    lastSheet.calls.all fun i => Map.tells (lastSheet.stateOf i ++ lastSheet.extra) (a.toUInt16, .set [poleMap a.toUInt16])) = true := by native_decide
end Open

theorem _root_.Smb.Level.Room.Risen.opened {c : Plan.Core} (h : Risen c) : Opened c.p.ram := by
  have k (d) (hd : d ∈ Open.soonSheet.stateOf 0 ++ Open.soonSheet.extra) : d.2.mem (c.p.ram d.1) = true :=
    VS.sub_sound (List.all_eq_true.1 Open.risen_sheet d hd) (h.fits.glob _)
  exact .inl ⟨fun d hd => k d (List.mem_append_right _ hd), 0, Bed.Sheet.mem_calls.2 ⟨Nat.le_refl _, by decide⟩, fun d hd => k d (List.mem_append_left _ hd)⟩

/-- **Rows 0 to 7 of columns 193 to 199.** -/
theorem Opened.clear (h : Opened r) {a : UInt16} (ha : a ∈ Open.cleared) : Bare (r a) ∧ (a &&& 0xF ≠ 6 → r a = 0) := by
  have t := List.all_eq_true.1 Open.clear_ok a ha
  simp only [Bool.and_eq_true] at t
  have m := h.elim (fun h => Map.tells_mem t.1 h.1) fun h => Map.tells_mem t.2 h.1
  by_cases e : a &&& 0xF = 6
  · simp only [e, beq_self_eq_true, ite_true, VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at m
    exact ⟨m, fun n => absurd e n⟩
  · have e' : (a &&& 0xF == 6) = false := by simpa using e
    simp only [e', ite_false, Bool.false_eq_true, VS.mem, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at m
    exact ⟨.inl m, fun _ => m⟩

/-- From `soonSheet` to `lastSheet`, by the loader's place. -/
theorem Opened.sort (h : Opened r) (few : (r 0x73D).toNat ≤ 31) : (Open.soonSheet.Holds r ∧ ahead r ≤ 3263) ∨ (Open.lastSheet.Holds r ∧ 3264 ≤ ahead r) := by
  rcases h with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
  · obtain ⟨q, _, _⟩ := Bed.placed_end (List.all_eq_true.1 Open.soon_placed i hi) k
    have hj : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
    obtain ⟨_, _, _, _, f1, f2⟩ := Bed.end_facts (i := i) (by omega)
    by_cases s : i < 73
    · exact .inl ⟨⟨e, i, hi, k⟩, by omega⟩
    · have t := List.all_eq_true.1 Open.soon_last i (List.mem_range.2 (by omega))
      simp only [s, decide_false, Bool.false_or] at t
      exact .inr ⟨Bed.turned t (fun _ => rfl) e k, by omega⟩
  · obtain ⟨q, _, _⟩ := Bed.placed_end (List.all_eq_true.1 Open.last_placed i hi) k
    have hj : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    have := (Bed.end_facts (i := i) (by omega)).2.2.2.2.2
    exact .inr ⟨⟨e, i, hi, k⟩, by omega⟩

/-- The loader still draws. -/
theorem Opened.fin (h : Opened r) : r 0x72C ≠ 0xFF := by
  rcases h with ⟨_, i, hi, k⟩ | ⟨_, i, hi, k⟩
  · have hj : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
    rw [(Bed.placed_end (List.all_eq_true.1 Open.soon_placed i hi) k).2.2]; exact (Bed.end_facts (by omega)).2.1
  · have hj : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    rw [(Bed.placed_end (List.all_eq_true.1 Open.last_placed i hi) k).2.2]; exact (Bed.end_facts (by omega)).2.1

theorem keel_few (g : Keel 0 r) : (r 0x73D).toNat ≤ 31 := by have := g.count; split at this <;> omega

theorem Opened.late (h : Opened r) (g : Keel 0 r) (s : 2880 ≤ Scroll.screen r) : Openly r := by
  have gap := g.gap
  rcases h.sort (keel_few g) with w | w
  · omega
  · exact ⟨w.1, Nat.le_of_eq gap⟩

namespace Open
/-- Behind the end of the object list the loader is in column 202 or further. -/
theorem overs : ((List.range 157).all fun i => !(Map.value i 0x72C == 0x62) || decide (202 ≤ 16 * (Map.value i 0x725).toNat + (Map.value i 0x726).toNat)) = true := by native_decide
theorem over_of {S : Bed.Sheet} (t : (S.calls.all (Bed.placed S)) = true) (top : S.hi ≤ 156) (h : S.Holds r) (z : r 0x72C = 0x62) : 202 ≤ column r := by
  obtain ⟨_, i, hi, k⟩ := h
  have t := List.all_eq_true.1 t i hi
  have v (a : UInt16) (ha : a ∈ ([0x71F, 0x725, 0x726, 0x72C] : List UInt16)) : r a = Map.value i a := by
    simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 t a ha) k
  have o := List.all_eq_true.1 overs i (List.mem_range.2 (by have := (Bed.Sheet.mem_calls.1 hi).2; omega))
  rw [← v 0x72C (by decide), z] at o
  unfold column
  rw [v 0x725 (by decide), v 0x726 (by decide)]
  simpa using o
end Open

theorem Openly.opened (h : Openly r) : Opened r := .inr h.sheet

theorem Openly.base (h : Openly r) : Base r := by
  intro a ha
  have lt : a < 0x800 := by unfold footing at ha; bv_decide
  have t := List.all_eq_true.1 Open.base_ok a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at t
  simp only [ha, Bool.not_true, Bool.false_or] at t
  obtain ⟨e, i, hi, k⟩ := h.sheet
  simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 t i hi) fun x hx => (List.mem_append.1 hx).elim (k x) (e x)

#print axioms Risen.opened
#print axioms Opened.clear
#print axioms Openly.base
end Smb.Level.Surface
