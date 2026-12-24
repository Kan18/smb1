import Smb.Model.Play.Move
import Smb.Routine.PhysicsCall
import Smb.Routine.MovePlayerHorizontally
import Smb.Routine.AnimSpeed
import Smb.Routine.ImposeFriction

/-!
# The movement routines' theorems, in the model's functions

The ROM call theorems (ported: `movePlayerHorizontally_call`, `physics_call`) give RAM at the return as
the old closed forms (`mphRam`, `physicsRam`). Here: those agree with the model's `…Apply` outside the
junk cells `Junk` (scratch `$00`-`$07` and the stack below the handler's frame).
-/
namespace Smb.Sim
open Smb.Model.Play Smb.Routine

/-- Cells no routine of the play run reads before writing it: the scratch bytes and the stack below the
handler's return frame. -/
def Junk (i : UInt16) : Prop := i < 8 ∨ (0x180 ≤ i ∧ i ≤ 0x1F9)

theorem mph_agree (sp : UInt8) (hsp : 0x80 ≤ sp ∧ sp ≤ 0xF9) (ram : Ram) :
    Agree Junk (mphRam sp ram) (mphApply ram) := by
  intro i hi
  simp only [Junk, not_or, not_and] at hi
  unfold mphApply mphOf
  unfold movePlayerHorizontally
  have hst : (0x100 ||| sp.toUInt16) &&& 0x7FF ≠ i := by
    intro h; subst h; revert hi hsp; bv_decide
  simp only [mphRam, mphPos, mphLo, mphHi, mphCarry, pos24, sext, Ram.set, pageIdx, posIdx, forceIdx,
    UInt8.reduceAdd]
  have e1 : (UInt8.toUInt16 109 &&& 2047) = 0x6D := by decide
  have e2 : (UInt8.toUInt16 134 &&& 2047) = 0x86 := by decide
  have e3 : (1024 + UInt8.toUInt16 0 &&& 2047) = 0x400 := by decide
  simp only [e1, e2, e3]
  by_cases h : i = 0x400 ∨ i = 0x86 ∨ i = 0x6D
  · rcases h with rfl | rfl | rfl <;>
    · generalize ram 0x70E = js
      generalize ram 0x57 = v
      generalize ram 0x400 = mf
      generalize ram 0x86 = x
      generalize ram 0x6D = pg
      bv_decide
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h0 : (i == 0) = false ∧ (i == 1) = false ∧ (i == 2) = false := by
      simp only [beq_eq_false_iff_ne]; revert hi; bv_decide
    have b1 : (i == 0x400) = false := by simp [h1]
    have b2 : (i == 0x86) = false := by simp [h2]
    have b3 : (i == 0x6D) = false := by simp [h3]
    have b4 : (i == ((0x100 ||| sp.toUInt16) &&& 0x7FF)) = false := by simp [Ne.symm hst]
    simp only [b1, b2, b3, b4, h0.1, h0.2.1, h0.2.2, Bool.and_false, cond_false, if_neg h1, if_neg h2, if_neg h3]

set_option maxHeartbeats 4000000 in
theorem jump_eq (ram : Ram) : jumpRam ram = jumpApply ram := by
  funext i
  unfold jumpApply
  split
  next hs =>
    unfold jumpStart
    simp only [jumpRam, startsJump, jumpInOf, JumpIn.starts, Ram.set, Smb.Routine.jumpClass, Smb.Routine.tbl7,
      jumpMForce, fallMForce, jumpYSpeed, initMForce, Smb.Model.Play.jumpClass, Smb.Model.Play.tbl7, bne] at hs ⊢
    revert hs
    bv_decide
  next hs =>
    simp only [jumpRam, startsJump, jumpInOf, JumpIn.starts, bne, Smb.Routine.jumpClass, Smb.Routine.tbl7,
      jumpMForce, fallMForce, jumpYSpeed, initMForce] at hs ⊢
    revert hs
    bv_decide

theorem xphys_agree (ram : Ram) : Agree Junk (xphysRam ram) (xPhysApply ram) := by
  intro i hi
  simp only [Junk, not_or, not_and] at hi
  unfold xPhysApply xPhysics
  simp only [xphysRam, xPhysInOf, Ram.set]
  by_cases h : i = 0x450 ∨ i = 0x456 ∨ i = 0x702 ∨ i = 0x701 ∨ i = 0x783
  · rcases h with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [xRunning, xSpeedClass, xFrictionClass, Smb.Routine.tbl3, Smb.Model.Play.tbl3, bne]
      bv_decide
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have h0 : i ≠ 0 := by revert hi; bv_decide
    simp only [h0, h1, h2, h3, h4, h5, beq_false_of_ne, Bool.and_false, Bool.false_and, cond_false, if_false,
      ne_eq, not_false_eq_true, beq_eq_false_iff_ne]

/-! ## What composition uses: the read set and the write set, without the bodies -/

theorem mphApply_respects : Respects Junk mphApply := by
  intro r r' h i hi
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  have r1 : r 0x70E = r' 0x70E := e _ (by simp [Junk])
  have r2 : r 0x57 = r' 0x57 := e _ (by simp [Junk])
  have r3 : r 0x400 = r' 0x400 := e _ (by simp [Junk])
  have r4 : r 0x86 = r' 0x86 := e _ (by simp [Junk])
  have r5 : r 0x6D = r' 0x6D := e _ (by simp [Junk])
  unfold mphApply mphOf
  simp only [Ram.set, r1, r2, r3, r4, r5, e i hi]

theorem mphApply_frame (r : Ram) (i : UInt16) (h1 : i ≠ 0x400) (h2 : i ≠ 0x86) (h3 : i ≠ 0x6D) :
    mphApply r i = r i := by
  unfold mphApply; simp only [Ram.set, h1, h2, h3, ite_false]

theorem jumpApply_respects : Respects Junk jumpApply := by
  intro r r' h i hi
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  have hin : jumpInOf r = jumpInOf r' := by
    simp only [jumpInOf, e 0x70E (by simp [Junk]), e 0x0A (by simp [Junk]),
      e 0x0D (by simp [Junk]), e 0x1D (by simp [Junk]), e 0x704 (by simp [Junk]),
      e 0x782 (by simp [Junk]), e 0x9F (by simp [Junk]), e 0xB5 (by simp [Junk]),
      e 0xCE (by simp [Junk]), e 0x700 (by simp [Junk]), e 0x47D (by simp [Junk]),
      e 0x754 (by simp [Junk])]
  unfold jumpApply
  rw [hin]
  split
  · simp only [Ram.set, e 0xB5 (by simp [Junk]), e 0xCE (by simp [Junk]), e i hi]
  · exact e i hi

theorem jumpApply_frame (r : Ram) (i : UInt16) (h : ¬ (i = 0x782 ∨ i = 0x416 ∨ i = 0x433 ∨ i = 0x707 ∨
    i = 0x708 ∨ i = 0x1D ∨ i = 0x706 ∨ i = 0x709 ∨ i = 0x70A ∨ i = 0x9F ∨ i = 0xFF)) : jumpApply r i = r i := by
  simp only [not_or] at h
  unfold jumpApply; split
  · simp only [Ram.set, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2, ite_false]
  · rfl

theorem xPhysApply_respects : Respects Junk xPhysApply := by
  intro r r' h i hi
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  have hin : xPhysInOf r = xPhysInOf r' := by
    simp only [xPhysInOf, e 0x1D (by simp [Junk]), e 0x700 (by simp [Junk]),
      e 0x74E (by simp [Junk]), e 0x0C (by simp [Junk]), e 0x45 (by simp [Junk]),
      e 0x0A (by simp [Junk]), e 0x783 (by simp [Junk]), e 0x703 (by simp [Junk]),
      e 0x0E (by simp [Junk]), e 0x33 (by simp [Junk])]
  unfold xPhysApply
  rw [hin]
  simp only [Ram.set, e i hi]

theorem xPhysApply_frame (r : Ram) (i : UInt16) (h : ¬ (i = 0x450 ∨ i = 0x456 ∨ i = 0x702 ∨ i = 0x701 ∨
    i = 0x783)) : xPhysApply r i = r i := by
  simp only [not_or] at h
  unfold xPhysApply; simp only [Ram.set, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, ite_false]

/-- `PlayerPhysicsSub` (not climbing): the ROM's closed form agrees with the model's. -/
theorem physics_agree (ram : Ram) : Agree Junk (physicsRam ram) (physicsApply ram) := by
  unfold physicsRam physicsApply; rw [jump_eq]; exact xphys_agree _

theorem anim_eq (ram : Ram) : animRam ram = animApply ram := by
  funext i
  unfold animApply animOf animSpeed
  simp only [animRam, skidStops, Ram.set, bne]
  by_cases h : i = 0x70C ∨ i = 0x703 ∨ i = 0x57 ∨ i = 0x705 ∨ i = 0x45
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> bv_decide
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [h1, h2, h3, h4, h5, beq_false_of_ne, Bool.and_false, Bool.false_and, Bool.or_false, cond_false,
      ite_false, ne_eq, not_false_eq_true, beq_eq_false_iff_ne, Bool.false_or]

theorem fric_eq (lr : UInt8) (ram : Ram) : frictionRam lr ram = fricApply lr ram := by
  funext i
  unfold fricApply fricOf imposeFriction
  simp only [frictionRam, frictionDir, frictionForce, frictionSpeed, frictionAbs, frictionClamped, frictionRaw,
    Ram.set, bne]
  by_cases h : i = 0x705 ∨ i = 0x57 ∨ i = 0x700
  · rcases h with rfl | rfl | rfl <;> bv_decide
  · simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, beq_false_of_ne, Bool.and_false, Bool.false_and, cond_false, ite_false, ne_eq,
      not_false_eq_true, beq_eq_false_iff_ne]

theorem animApply_respects : Respects Junk animApply := by
  intro r r' h i hi
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  have hin : animOf r = animOf r' := by
    simp only [animOf, e 0x700 (by simp [Junk]), e 0x6FC (by simp [Junk]), e 0x45 (by simp [Junk]),
      e 0x33 (by simp [Junk]), e 0x57 (by simp [Junk]), e 0x705 (by simp [Junk]), e 0x703 (by simp [Junk])]
  unfold animApply
  rw [hin]
  simp only [Ram.set, e i hi]

theorem fricApply_respects (lr : UInt8) : Respects Junk (fricApply lr) := by
  intro r r' h i hi
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  have hin : fricOf lr r = fricOf lr r' := by
    simp only [fricOf, e 0x490 (by simp [Junk]), e 0x57 (by simp [Junk]), e 0x705 (by simp [Junk]),
      e 0x702 (by simp [Junk]), e 0x701 (by simp [Junk]), e 0x456 (by simp [Junk]), e 0x450 (by simp [Junk])]
  unfold fricApply
  rw [hin]
  simp only [Ram.set, e i hi]

theorem mphOf_respects {r r' : Ram} (h : Agree Junk r r') : mphOf r = mphOf r' := by
  have e : ∀ a, ¬ Junk a → r a = r' a := h
  simp only [mphOf, e 0x70E (by simp [Junk]), e 0x57 (by simp [Junk]), e 0x400 (by simp [Junk]),
    e 0x86 (by simp [Junk]), e 0x6D (by simp [Junk])]

end Smb.Sim
