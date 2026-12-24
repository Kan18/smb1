import Smb.Level.Surface.BriskEntry

/-!
# From low down: within 34 movements, so `Coming` up to pixel 3048.5

`within_low` (`BriskWithin.lean`) says 50 movements; 34 are enough (33 are not). So who has jumped and is low down is `Coming` anywhere left of pixel 3048.5 (`coming_low`), however he rises: nothing is asked of where he is
in the stairs. Pixel 3048.5 is the bound of `Coming.foot`; the 34 movements would allow pixel 3058.5.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play

def lowBlock34 (g d : UInt8) (i j : Nat) : Bool := cover 34 (0x9700 + 64 * i : Nat) (0x9700 + 64 * i + 63 : Nat) (-(16 * j : Nat) - 16) (-(16 * j : Nat) - 1) g.toNat d.toNat
theorem low_blocks34 : ∀ g ∈ pulls, ∀ i : Nat, i < 100 → ∀ j : Nat, j < 90 → lowBlock34 g.1 g.2 i j = true := by native_decide
theorem lands_still34 : lands 34 0x9700 0 = true := by decide +kernel

theorem strong_34 {a : AirS} (h : Strong a) : Within 34 a := Within.upto (n := 0) h (Nat.zero_le _)

attribute [local irreducible] Within cover lands stout

/-- **From everywhere low down**, for every speed. -/
theorem within_34 {a : AirS} (pull : (a.g, a.d) ∈ pulls) (lo : 0x9700 ≤ a.p) (hi : a.p < 0xB000) : Within 34 a := by
  have l := UInt16.le_iff_toNat_le.1 lo
  have h := UInt16.lt_iff_toNat_lt.1 hi
  rw [show (0x9700 : UInt16).toNat = 38656 from rfl] at l
  rw [show (0xB000 : UInt16).toNat = 45056 from rfl] at h
  by_cases dn : a.w < 0x8000
  · exact lands_within (n := 34) (p := 0x9700) (w := 0) lands_still34 pull (by omega) (by rw [(sw_dn dn).1]; omega) hi
  have up := u16_dn dn
  obtain ⟨s, l1, l2⟩ := sw_up up
  by_cases v : sw a.w ≤ -1440
  · exact strong_34 (stout_strong (p := 0xB000) (w := -1440) pull (low_fast _ pull) (by omega) v)
  have b := low_blocks34 _ pull ((a.p.toNat - 38656) / 64) (by omega) ((65535 - a.w.toNat) / 16) (by omega)
  unfold lowBlock34 at b
  exact cover_within 34 _ _ _ _ b pull (by omega) (by omega) (by omega) (by omega) hi
end Smb.Level.Surface.FrontOf

namespace Smb.Level.Surface.Steer
open Smb Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Soon Smb.Model.Play

variable {r : Ram}

/-- **`Coming` left of pixel 3048.5**, as `coming_enters`. -/
theorem coming_low (A : Falling.Airy r) (R : Rove r) (j : Jumped r) (hi : placeR r < 780416) : Coming r := by
  refine coming_of A j (fun o _ st => ?_) fun _ _ _ _ _ => .inl (by omega)
  by_cases p : (airOf r).p ≤ 0x9700
  · exact .inl (.strong st (.high j p))
  · exact .inr ⟨st, 34, FrontOf.within_34 (a := airOf r) j (UInt16.le_of_lt (UInt16.not_le.1 p)) ((R.grounded o).air st), by omega⟩

#print axioms coming_low
end Smb.Level.Surface.Steer
