import Smb.Level.Surface.Laid
import Smb.Level.Surface.WideWhole
import Smb.Level.Surface.FairWhole

/-!
# Out of the exit pipe, at any size

What is carried from the exit pipe to the pole holds when he comes out of it: `Risen.rove`, `Risen.wide` (`Wide.Whole`), and `Laid`, `Sound` and the enemies, which are proved elsewhere.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Rove)
open Smb.Level.Surface.Soon

variable {c : Plan.Core} {p : Nat}

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_cells : (([(0x57, 0), (0x33, 1), (0x45, 0), (0x703, 0), (0x705, 0), (0x700, 0), (0x701, 0), (0x9F, 0), (0x433, 0), (0x709, 0), (0x70A, 0x28), (0x1D, 0), (0xCE, 0x90),
    (0x416, 0), (0xB5, 1), (0x785, 0), (0x755, 0x38), (0x71A, 0x0A), (0x71C, 0), (0x6D, 0x0A), (0x86, 0x38), (0x400, 0)] : List (UInt16 × UInt8)).all
    fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.is (h : Risen c) {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x57, 0), (0x33, 1), (0x45, 0), (0x703, 0), (0x705, 0), (0x700, 0), (0x701, 0), (0x9F, 0),
    (0x433, 0), (0x709, 0), (0x70A, 0x28), (0x1D, 0), (0xCE, 0x90), (0x416, 0), (0xB5, 1), (0x785, 0), (0x755, 0x38), (0x71A, 0x0A), (0x71C, 0), (0x6D, 0x0A), (0x86, 0x38), (0x400, 0)] : List (UInt16 × UInt8))) :
    c.p.ram a = v := h.fits.byte (List.all_eq_true.1 arrival_cells (a, v) m)

theorem _root_.Smb.Level.Room.Risen.place (h : Risen c) : placeR c.p.ram = 2616 * 256 := by
  unfold placeR
  rw [h.is (a := 0x6D) (v := 0x0A) (by simp), h.is (a := 0x86) (v := 0x38) (by simp), h.is (a := 0x400) (v := 0) (by simp)]; decide

theorem _root_.Smb.Level.Room.Risen.rove (h : Risen c) : Rove c.p.ram where
  grounded := (Wide.risen_posed h).footing.1
  page := (Wide.risen_posed h).footing.2
  lifted := fun _ up => absurd (h.is (by simp)) up.1
  sane := by
    unfold Smb.Bound.Opening33.readX
    rw [h.is (a := 0x57) (v := 0) (by simp), h.is (a := 0x705) (v := 0) (by simp), h.is (a := 0x33) (v := 1) (by simp), h.is (a := 0x45) (v := 0) (by simp),
      h.is (a := 0x700) (v := 0) (by simp), h.is (a := 0x703) (v := 0) (by simp)]
    exact ⟨by decide, by decide, by decide, by decide⟩
  near _ far := by rw [h.place] at far; omega

/-- The screen is at pixel 2560 and he is 56 pixels right of its edge. -/
theorem _root_.Smb.Level.Room.Risen.wide (h : Risen c) (hp : 2636 ≤ p) : Wide.Whole p c.p.ram := by
  have l : (hc c.p.ram).L.toNat = 2560 := by
    simp only [HC.L, hc, h.is (a := 0x71A) (v := 0x0A) (by simp), h.is (a := 0x71C) (v := 0) (by simp)]; decide
  have d : Wide.dist c.p.ram = 56 := by
    unfold Wide.dist Push.px
    rw [l, h.is (a := 0x6D) (v := 0x0A) (by simp), h.is (a := 0x86) (v := 0x38) (by simp)]; decide
  refine ⟨h.laid.hale, by omega, by omega, .inl (by omega), .inl ?_⟩
  rw [h.is (a := 0x755) (v := 0x38) (by simp), h.is (a := 0x86) (v := 0x38) (by simp), h.is (a := 0x71C) (v := 0) (by simp)]; decide

#print axioms Risen.rove
#print axioms Risen.wide
end Smb.Level.Surface
