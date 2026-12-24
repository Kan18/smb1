import Smb.Model.Game.BonusCoinLink
import Smb.Model.Play.Move

/-! Direct motion-projection links for the two launch tables and the
bonus-room step. The projections agree with the old Routine/ModelBridge;
the left-hand sides here are the actual game-step functions. -/
namespace Smb.Bound.LaunchMotion
open Smb.Model.Play
open Smb.Model.Game.BonusCoinLink (tR)
open Smb.Movement (S)

private theorem jump_table (x v0 v1 v2 v3 v4 v5 v6 : UInt8) :
    tbl7 v0 v1 v2 v3 v4 v5 v6 (jumpClass 0 0 x) =
    Movement.tbl5 v0 v1 v2 v3 v4 (Movement.jumpClass x) := by
  by_cases a : x < 9 <;> by_cases b : x < 16 <;> by_cases c : x < 25 <;> by_cases d : x < 28 <;>
    simp only [jumpClass,Movement.jumpClass,a,b,c,d,ne_self_iff_false,ite_false,ite_true] <;> rfl

private theorem dry_fraction : ∀ k, Movement.tbl5 0 0 0 0 0 k = 0
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

theorem jump_project (r : Ram) (dry : r 0x704 = 0) (spring : r 0x70E = 0) :
    (tR (jumpApply r)).s = Movement.jumpStart (r 0x0A &&& 0x80) (tR r).s := by
  have classes : jumpClass 0 (r 0x47D) (r 0x700) = jumpClass 0 0 (r 0x700) := by
    simp only [jumpClass,ne_self_iff_false,ite_false]
  have active : (jumpInOf r).starts =
      ((r 0x0A &&& 0x80 != 0) && ((tR r).s.prevA == 0) && ((tR r).s.st == 0)) := by
    simp only [jumpInOf,JumpIn.starts,dry,spring,tR,beq_self_eq_true,Bool.true_and,
      bne_self_eq_false,Bool.false_and,Bool.or_false]
  unfold jumpApply Movement.jumpStart
  rw [← active]
  split
  · simp (config := { decide := true }) only [jumpStart,jumpInOf,dry,classes,jump_table,tR, Ram.set,
      ne_self_iff_false,false_and,ite_false,ite_true,dry_fraction]
  · rfl

/-- X_Physics only writes the running timer among the 17 projection cells. -/
theorem xphysics_project (r : Ram) (land : r 0x74E ≠ 0) :
    (tR (xPhysApply r)).s = Movement.timerSet (r 0x0C) (r 0x0A &&& 0x40 != 0) (tR r).s := by
  unfold xPhysApply Movement.timerSet
  by_cases state : r 0x1D = 0 <;> by_cases direction : r 0x0C = r 0x45 <;>
    by_cases pressed : r 0x0A &&& 0x40 = 0 <;>
    simp (config := {decide := true}) only [xPhysics,xPhysInOf,tR, Ram.set,
      beq_iff_eq,bne_iff_ne, Bool.and_eq_true, state,land,direction,pressed,
      eq_self, ne_self_iff_false, and_false,false_and,and_true,true_and,not_false_eq_true,ite_true,ite_false] <;> simp_all [ne_eq]

theorem physics_project (r : Ram) (dry : r 0x704 = 0) (spring : r 0x70E = 0) (land : r 0x74E ≠ 0) :
    (tR (physicsApply r)).s = Movement.timerSet (r 0x0C) (r 0x0A &&& 0x40 != 0)
      (Movement.jumpStart (r 0x0A &&& 0x80) (tR r).s) := by
  have keep (a : UInt16) (h : a = 0x74E ∨ a = 0x0C ∨ a = 0x0A) : jumpApply r a = r a := by
    unfold jumpApply
    split
    · rcases h with rfl | rfl | rfl <;> rfl
    · rfl
  unfold physicsApply
  rw [xphysics_project _ (by rwa [keep _ (by decide)]),keep _ (by decide),keep _ (by decide),jump_project _ dry spring]

#print axioms physics_project
#print axioms jump_project
end Smb.Bound.LaunchMotion
