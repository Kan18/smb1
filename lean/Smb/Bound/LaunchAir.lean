import Smb.Bound.LaunchGround

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement

/-- The airborne row uses the unmasked pad to decide whether to call
ImposeFriction at all. A side collision can mask the direction inside it. -/
private def airPrep (r : Ram) :=
  if r 0x0C = 0 then r else fricApply (r 0x0C) r

private theorem air_friction (r : Ram) (air : r 0x1D ≠ 0) (cap : r 0x456 < 0x80) :
    tR (airPrep r) = {tR r with s := rowFriction r (tR r).s} := by
  unfold airPrep rowFriction
  split <;> rename_i lr
  · simp only [tFriction,tR,lr,air,bne_iff_ne,beq_iff_eq, Bool.or_eq_true,ne_eq,
      or_false,ite_false,not_true_eq_false,not_false_eq_true]
  · exact friction_project r _ (by simp [lr]) cap

theorem air_project (r : Ram) (air : r 0x1D ≠ 0) (spring : r 0x70E = 0)
    (engine : r 0x0E ≠ 0x0B) (range : r 0x9F + 0x40 < 0x80) (cap : r 0x456 < 0x80) :
    let t := tR r
    let s := rowFriction r t.s
    tR (airApply r) = tFall { t with s, pos := advance t.pos s.v } := by
  let f := airPrep r
  let m := (mphApply f).set 0x6FF (mphOf f).a
  have keep (a : UInt16) (ha : a ∈ ([0x70E,0x1D,0x9F] : List UInt16)) : f a = r a := by
    dsimp only [f,airPrep]
    split
    · rfl
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl <;> exact SpeedPlay.fric_frame _ _ _ (by decide) (by decide) (by decide)
  have mkeep (a : UInt16) (ha : a ∈ ([0x1D,0x9F] : List UInt16)) : m a = r a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact (Smb.Sim.mphApply_frame _ _ (by decide) (by decide) (by decide)).trans (keep _ (by decide))
  simp only [airApply,engine,ite_false]
  change tR (gravApply m) = _
  rw [gravity_project _ (by rwa [mkeep 0x1D (by decide)]) (by rwa [mkeep 0x9F (by decide)])]
  have move := horizontal_project f (by rwa [keep 0x70E (by decide)])
  change tR m = {tR f with pos := advance (tR f).pos (tR f).s.v} at move
  rw [move,show tR f = _ from air_friction r air cap]

private theorem update_force (r : Ram) (v : UInt8) :
    tR (r.set 0x709 v) = {tR r with s := {(tR r).s with g := v}} := by
  simp (config := {decide := true}) only [tR,Ram.set,ite_true,ite_false]

/-- The release test and vertical displacement guard in JumpSwimSub read the
saved A bit from the previous frame. -/
theorem jump_force (r : Ram) :
    (airFall r = true) ↔
      ((r 0x9F < 0x80 ∨ ¬(r 0x0A &&& 0x80 ≠ 0 ∧ (tR r).s.prevA ≠ 0)) ∧
       (r 0x9F < 0x80 ∨ r 0x708 - r 0xCE ≥ r 0x706)) := by
  simp only [airFall,tR,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  bv_decide

theorem jump_force_project (r : Ram) :
    tR (jsPreApply r) =
      if airFall r then {tR r with s := {(tR r).s with g := (tR r).s.gfall}} else tR r := by
  unfold jsPreApply; split
  · exact update_force _ _
  · rfl

#print axioms air_project
end Smb.Bound.LaunchMotion
