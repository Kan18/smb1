import Smb.Bound.RoomPathsCells
import Smb.Bound.SurfaceNormal
import Smb.Sim.MsPreSeg
import Smb.Sim.AirSeg
import Smb.Sim.SpikeInv

/-! Prefix of a current wide game update. Reuse LaunchTerrainStep's
adaptation of old BonusBufSub.preT and SurfaceNormal's movement guards. -/
namespace Smb.Bound.RoomPaths
open Smb Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Movement
open Smb.Routine.BonusHandleCoin (bonusTCells)
open Smb.Model.Game.BonusCoinLink (tR bufMapOf bufMapOf_congr)
open Smb.Model.Game.BonusFrame (withA)
open LaunchMotion SurfaceTiming SpeedPlay
open Smb.Routine.BonusBufSub (preT)
set_option maxRecDepth 8000

private def tick (p : Ram) : Ram := inc09 (tDecN (tTop p) (tCtrl p))

private theorem tick_pose (p : Ram) : tR (tick p) = terrainTimers (tR p) := by
  have tm (i : UInt16) (h : i = 0x783 ∨ i = 0x784) :
      tick p i = if p i != 0 then p i - 1 else 0 := by
    have top : i ≤ 0x780 + (tTop p).toUInt16 := by
      unfold tTop; cases (p 0x77F - 1) &&& 0x80 != 0 <;> rcases h with rfl|rfl <;> decide
    rcases h with rfl|rfl <;> simp [tick,inc09,tDecN,tCtrl,top] <;> split <;> simp_all
  have t := tm 0x783 (.inl rfl)
  have u := tm 0x784 (.inr rfl)
  unfold tR terrainTimers
  rw [t,u]
  rfl

private theorem core_keeps (p : Ram) : Keeps p (coreApply p) := by
  have check : keys.all (fun i => i != 0x6FC && i != 0x1FA && i != 0x1FB) = true := by native_decide
  intro i hi
  have h := List.all_eq_true.mp check i hi
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  simp [coreApply,h]

theorem control_obs {r : Ram} {a b : UInt8} (awake : paused (afterPause r a b) = false)
    (run : r 0x747 = 0) : tR (controlRam r a b) = terrainTimers (tR r) ∧
    bufMapOf (controlRam r a b) = bufMapOf r := by
  let p := afterPause r a b
  have clk : p 0x747 = 0 := by simpa [p,afterPause,pauseSt,pauseApply,Ram.set] using run
  have eq : timersApply p = rotApply (tick p) := by
    funext i
    unfold paused at awake
    unfold timersApply
    rw [show (p 0x776 &&& 1 != 0) = false from awake,Bool.cond_false,clk]
    rfl
  have map : bufMapOf (tick p) = bufMapOf p := by
    apply bufMapOf_congr
    intro i l u
    have ne : i ≠ 0x09 ∧ i ≠ 0x747 ∧ i ≠ 0x77F ∧ ¬ 0x780 ≤ i := by bv_decide
    simp [tick,inc09,tDecN,tCtrl,ne]
  change tR (coreApply (timersApply p)) = _ ∧ bufMapOf (coreApply (timersApply p)) = _
  rw [eq]
  obtain ⟨m,k⟩ := ((rot_keeps (tick p)).trans (core_keeps _)).obs
  have st : Keeps r p := pause_keeps r a b
  rw [m,k,tick_pose,map,st.obs.1,st.obs.2]
  exact ⟨rfl,rfl⟩

def moved (q : Ram) := ctrl2Apply (mvConc (prepared q))

private theorem motion_eq (F : Fns0) {q : Ram} (h : Mobile q) : controlMotion F q = moved q := by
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

theorem probe_map (q : Ram) : bufMapOf (preProbe q) = bufMapOf q := by
  apply bufMapOf_congr
  intro i l u
  have ck : keys.all (fun a => !(0x500 ≤ a && a ≤ 0x69F) || quiet a) = true := by native_decide
  have h := List.all_eq_true.mp ck i (buf_key l u)
  have safe : quiet i = true := by simpa [l,u] using h
  rw [probe_read _ _ safe]
  apply ctrl_frame <;> simp only [beq_eq_false_iff_ne] <;> bv_decide

/-- Physical conditions at controller dispatch and after horizontal movement.
No equation about the projected pose or buffer is needed. -/
structure Motion (q : Ram) : Prop where
  mobile : Mobile q
  land : q 0x74E ≠ 0
  dry : q 0x704 = 0
  spring : q 0x70E = 0
  enabled : q 0x70B = 0
  states : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2
  speed : q 0x9F + 0x40 < 0x80
  left : Exec.Routine.clampLeft (moved q) = false
  right : Exec.Routine.clampRight (moved q) = false

def input (q : Ram) := padInput (q 0x6FC) (q 0x783 != 0)

theorem probe_obs (F : Fns0) {r : Ram} {a b : UInt8} (awake : paused (afterPause r a b) = false)
    (run : r 0x747 = 0) (m : Motion (controlRam r a b)) :
    let q := controlRam r a b
    let x := input q
    tR (preProbe q) = withA (preT x (tR r)) (tR r).s.prevA ∧
    bufMapOf (preProbe q) = bufMapOf r ∧ preProbe q 0x0A &&& 0x80 = heldA x := by
  let q := controlRam r a b
  obtain ⟨pose,map⟩ := control_obs awake run
  have step := to_preT F q (tR r) pose m.mobile.routine m.land m.dry m.spring m.enabled m.states m.speed
  rw [motion_eq F m.mobile] at step
  refine ⟨(scroll_pose (moved q) m.left m.right).trans step,(probe_map q).trans map,?_⟩
  change preProbe q 0x0A &&& 0x80 = _
  rw [probe_read q _ (by decide)]
  exact (ctrl_inputs q m.mobile.routine m.land).2.1

theorem probe_control {r : Ram} {a b : UInt8} (p : inPlay r = true)
    (h : Motion (controlRam r a b)) :
    let call := preProbe (controlRam r a b)
    inPlay call = true ∧ call 0x70E = 0 ∧ call 0x0E = 8 ∧ call 0x704 = 0 ∧ call 0x74E ≠ 0 := by
  let q := controlRam r a b
  have play : inPlay q = true := (core_keeps _).play ((timer_dispatch r a b).2.1.trans p)
  dsimp only
  rw [inPlay,probe_read _ 0x770 (by decide),probe_read _ 0x772 (by decide),
    probe_read _ 0x70E (by decide),probe_read _ 0x0E (by decide),
    probe_read _ 0x704 (by decide),probe_read _ 0x74E (by decide)]
  have keep (i : UInt16) (hi : i ∈ ([0x770,0x772,0x70E,0x0E,0x704,0x74E] : List UInt16)) :
      ctrlInApply q i = q i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide)
  simp only [← show q = controlRam r a b from rfl,keep _ (by decide : (0x770 : UInt16) ∈ _),
    keep _ (by decide : (0x772 : UInt16) ∈ _),keep _ (by decide : (0x70E : UInt16) ∈ _),
    keep _ (by decide : (0x0E : UInt16) ∈ _),keep _ (by decide : (0x704 : UInt16) ∈ _),
    keep _ (by decide : (0x74E : UInt16) ∈ _)]
  exact ⟨play,h.spring,h.mobile.routine,h.dry,h.land⟩

theorem probe_static (q : Ram) {i : UInt16}
    (hi : i ∈ ([0x716,0x754,0x753,0x300,0x1B,0x71F,0x79F,0x7F8,0x7F9,0x7FA,0x756] : List UInt16)) :
    preProbe q i = q i := by
  have ck : ([0x716,0x754,0x753,0x300,0x1B,0x71F,0x79F,0x7F8,0x7F9,0x7FA,0x756] :
      List UInt16).all (fun i => quiet i && i != 0x0A) = true := by native_decide
  have h := List.all_eq_true.mp ck i hi
  simp only [Bool.and_eq_true,bne_iff_ne] at h
  rw [probe_read _ _ h.1]
  have mask := h.1
  simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',List.contains_cons,List.contains_nil,
    Bool.or_eq_false_iff,beq_eq_false_iff_ne] at mask
  obtain ⟨_,_,a,b,c,_⟩ := mask
  exact ctrl_frame _ _ (beq_eq_false_iff_ne.mpr a) (beq_eq_false_iff_ne.mpr h.2)
    (beq_eq_false_iff_ne.mpr c) (beq_eq_false_iff_ne.mpr b)

theorem probe_small {q : Ram} (small : q 0x754 = 1) : preProbe q 0x714 = 0 := by
  let p := prepared q
  have size : ctrlInApply q 0x754 = 1 :=
    (ctrl_frame q _ (by decide) (by decide) (by decide) (by decide)).trans small
  have prep : p 0x714 = 0 := by
    change xPhysApply (jumpApply (crouchApply (ctrlInApply q))) 0x714 = 0
    rw [xPhysApply_frame _ _ (by decide),jumpApply_frame _ _ (by decide)]
    simp [crouchApply,size]
  have mv : mvConc p 0x714 = p 0x714 := by
    unfold mvConc
    split
    · exact onGroundApply_keep _ _ (by decide)
    split
    · exact jumpSwim_keep _ _ (by decide)
    · exact falling_keep _ _ (by decide)
  change scrollApply (ctrl2Apply (mvConc p)) 0x714 = _
  rw [scrollApply_keep _ _ (by decide) (by decide)]
  exact mv.trans prep

#print axioms probe_obs
end Smb.Bound.RoomPaths
