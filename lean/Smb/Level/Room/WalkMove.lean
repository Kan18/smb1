import Smb.Level.Play.Normal
import Smb.Bound.RoomPathsGuards

/-!
# Mario's routine as the step of the movement model

`Stepped.pre`: between `$B0E9` and `$B15A` he moves as `preT` says, `preT` being the part of the model's frame `tStepF` before the
collision, unless the edge of the screen holds him; the block buffer is not touched. Nothing here is about one level or one room.
-/
namespace Smb.Level.Room
open Smb Smb.Plan Smb.Sim Smb.Model.Play Smb.Model.Game Smb.Movement Smb.Level.Play
open Smb.Bound Smb.Bound.LaunchMotion Smb.Bound.SurfaceTiming Smb.Bound.RoomPaths Smb.Bound.SpeedPlay
open Smb.Model.Game.BonusCoinLink (tR bufMapOf projections_agree)
open Smb.Model.Game.BonusFrame (withA)
open Smb.Routine.BonusBufSub (preT)
open Smb.Routine.BonusHandleCoin (bonusTCells)
set_option maxRecDepth 8000

/-- The two names of one function. -/
theorem moveRam_probe (r : Ram) : moveRam r = preProbe r := by
  unfold moveRam preProbe
  congr 3
  change stepRam (msPreApply (ctrlInApply r)) = mvConc (msPreApply (ctrlInApply r))
  generalize msPreApply (ctrlInApply r) = q
  unfold stepRam mvConc
  by_cases h0 : q 0x1D = 0
  · simp [h0]
  · by_cases h1 : q 0x1D = 1 <;> simp [h0, h1]

/-- Some functions for the slots of the game model that the theorems below do not use. -/
def noFns : Fns0 := ⟨id, id, id, id, id, id, id, id, id, id⟩

/-! ## From `RoomPathsMotion`, where these are private -/

theorem motion_eq (F : Fns0) {q : Ram} (h : Mobile q) : controlMotion F q = moved q := by
  let p := prepared q
  have m : p 0x70B = 0 := h.mobile
  have dry : (p.set 0x789 0x18) 0x704 = 0 := h.dry
  have spring : (p.set 0x789 0x18) 0x70E = 0 := h.spring
  have speed : (p.set 0x789 0x18) 0x9F + 0x40 < 0x80 := h.speed
  change ctrl2Apply (movePart _ p) = ctrl2Apply (mvConc p)
  rcases h.states with st|st|st
  all_goals change p 0x1D = _ at st
  all_goals simp [movePart,mvConc,m,st,Fns0.full,dry,spring,speed,
    Smb.Exec.Play.jumpSwimApply_eq,Smb.Exec.Play.fallingApply_eq]

private theorem scroll_pose (r : Ram) (left : Exec.Routine.clampLeft r = false)
    (right : Exec.Routine.clampRight r = false) : tR (relApply (scrollApply r)) = tR r := by
  apply BonusHead.tR_congr
  intro i hi
  have test : bonusTCells.all (fun a => !junkB a && (a == 0x86 || a == 0x6D || a == 0x57 ||
      !scW.contains a) && a != 0x3AD && a != 0x3B8) = true := by native_decide
  have h := List.all_eq_true.mp test i hi
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at h
  simp only [relApply,beq_eq_false_iff_ne.mpr h.2,beq_eq_false_iff_ne.mpr h.1.2,Bool.cond_false]
  rcases h.1.1.2 with ((rfl|rfl)|rfl)|keep
  case inr => exact scrollApply_keep r i h.1.1.1 keep
  all_goals
    rw [← Exec.Play.scrollApply_eq]
    simp only [Exec.Play.scrollApply,Exec.Routine.scrollRam,left,right,
      Exec.Routine.stopsSpeed,Bool.false_and,Bool.or_self,Exec.Routine.gxoRam,Exec.Routine.scrMid]
    simp

private def quiet (a : UInt16) := !junkB a && !msW.contains a && !airW.contains a &&
    !ogW.contains a && !scW.contains a &&
    !([0x789,0x6FC,0x0B,0x0C,0x499,0x45,0x3AD,0x3B8] : List UInt16).contains a

private theorem probe_read (q : Ram) (i : UInt16) (h : quiet i = true) :
    preProbe q i = ctrlInApply q i := by
  simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',List.contains_cons,List.contains_nil,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨nj,ms⟩,air⟩,og⟩,sc⟩,set,_,_,_,box,dir,x,y,_⟩ := h
  let p := prepared q
  have move : mvConc p i = p i := by
    unfold mvConc
    split
    · exact (onGroundApply_keep _ i og).trans (Ram.set_ne _ _ set)
    split
    · exact (jumpSwim_keep _ i air).trans (Ram.set_ne _ _ set)
    · exact (falling_keep _ i air).trans (Ram.set_ne _ _ set)
  change relApply (scrollApply (ctrl2Apply (mvConc p))) i = _
  simp only [relApply,beq_eq_false_iff_ne.mpr x,beq_eq_false_iff_ne.mpr y,Bool.cond_false,
    scrollApply_keep _ i nj sc,ctrl2Apply,beq_eq_false_iff_ne.mpr box,beq_eq_false_iff_ne.mpr dir,
    Bool.false_and,move]
  exact msPreApply_keep _ _ ms

/-- `probe_obs` for any state `q` that `Motion` covers, without the timers' step before it. -/
theorem call_obs (F : Fns0) {q : Ram} {t : T} (m : Motion q) (timed : tR q = terrainTimers t) :
    tR (preProbe q) = withA (preT (input q) t) t.s.prevA ∧ bufMapOf (preProbe q) = bufMapOf q ∧
      preProbe q 0x0A &&& 0x80 = heldA (input q) := by
  have step := to_preT F q t timed m.mobile.routine m.land m.dry m.spring m.enabled m.states m.speed
  rw [motion_eq F m.mobile] at step
  refine ⟨(scroll_pose (moved q) m.left m.right).trans step, probe_map q, ?_⟩
  rw [probe_read q _ (by decide)]
  exact (ctrl_inputs q m.mobile.routine m.land).2.1

/-- The routine is on the way that the movement theorem covers. -/
theorem Controls.steady {q : Ram} (h : Controls q) (eng : q 0x0E = 8) : Steady q := by
  have m := (h.motion eng).mobile
  exact ⟨h.states, m.states, m.mobile, m.spring, m.dry, m.speed⟩

/-- **His routine.** `t` is his state at the start of the frame; between that and `a` only the timers have gone down. -/
theorem Stepped.pre {a b : Ram} (s : Stepped a b) (h : Controls a) (eng : a 0x0E = 8) {t : T} (timed : tR a = terrainTimers t) :
    let x := input a
    tR b = withA (preT x t) t.s.prevA ∧ bufMapOf b = bufMapOf a ∧ b 0x0A &&& 0x80 = heldA x := by
  have ag := s.agree (Controls.steady h eng)
  rw [moveRam_probe] at ag
  obtain ⟨map, pose⟩ := projections_agree ag
  obtain ⟨p, m, k⟩ := call_obs noFns (h.motion eng) timed
  exact ⟨pose.trans p, map.trans m, by rw [ag 0x0A (by decide)]; exact k⟩

#print axioms Stepped.pre
end Smb.Level.Room
