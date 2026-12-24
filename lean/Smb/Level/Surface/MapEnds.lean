import Smb.Level.Surface.MapSteps
import Smb.Level.Surface.PoleGrab
import Smb.Level.Surface.CastleWall
import Smb.Level.Room.Climb

/-! # The first state of the loader's list is there at `Risen`, and from state 81 on the map around the pole and the castle's wall is known -/
namespace Smb.Level.Surface.Map
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem first_cells : (state 0).all (fun d => (gAt Rise.arrival.g d.1).sub d.2) = true := by native_decide

theorem risen_first {c : Plan.Core} (h : Room.Risen c) : Known (state 0) c.p.ram := by
  have t := List.all_eq_true.1 first_cells
  generalize state 0 = l at t ⊢
  exact fun d hd => VS.sub_sound (t d hd) (h.fits.glob d.1)

theorem state_tells {i : Nat} (hi : i ≤ final) {r : Ram} (s : Known (state i) r) (g : UInt16 → Bool) (v : UInt16 → UInt8) (from_ : Nat) (hf : from_ ≤ i)
    (low : ∀ a, g a = true → a < 0x800) (h : ((List.range 0x800).all fun a => !g a.toUInt16 || (List.range (final + 1)).all fun i => decide (i < from_) ||
      tells (state i) (a.toUInt16, .set [v a.toUInt16])) = true) (a : UInt16) (ha : g a = true) : r a = v a := by
  have t := List.all_eq_true.1 h a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 (low a ha)))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at t
  simp only [ha, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at t
  have t := tells_mem ((t i (List.mem_range.2 (Nat.lt_succ_of_le hi))).resolve_left (by omega)) s
  simpa [VS.mem] using t

/-- **The map around the pole**, once column 200 is drawn. -/
theorem state_base {i : Nat} (hi : i ≤ final) (h : 65 ≤ i) {r : Ram} (s : Known (state i) r) : Base r :=
  state_tells hi s footing poleMap 65 h (fun a ha => by unfold footing at ha; bv_decide) (by native_decide)
/-- **No wall before the castle**, once column 204 is drawn. -/
theorem state_clear {i : Nat} (hi : i ≤ final) (h : 81 ≤ i) {r : Ram} (s : Known (state i) r) : Clear r :=
  state_tells hi s gap (fun _ => 0) 81 h (fun a ha => by unfold gap at ha; bv_decide) (by native_decide)

#print axioms risen_first
#print axioms state_base
#print axioms state_clear
end Smb.Level.Surface.Map
