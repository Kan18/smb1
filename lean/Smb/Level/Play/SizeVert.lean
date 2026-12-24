import Smb.Level.Play.Sized

/-! # While his size changes he is not moved up or down -/
namespace Smb.Level.Play
open Smb Smb.Model.Play Smb.Level Smb.Level.Fall Stride
open Smb.Bound.Opening33 (source)

/-- His height behind his routine is the one before it. -/
theorem size_vert (r : Ram) (i : UInt16) (hi : i ∈ ([0xCE, 0xB5] : List UInt16)) : sizeRam r i = r i := by
  have pre : xPhysApply (source r) i = r i := by
    rw [phys_frame _ i (by revert i; decide)]
    unfold source
    rw [jump_frame _ i (by revert i; decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> simp (config := { decide := true }) [crouchApply, ctrlInApply]
  rw [← pre, sizeRam_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  unfold scrollApply
  rcases hi with rfl | rfl <;>
    · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
      rfl

#print axioms size_vert
end Smb.Level.Play
