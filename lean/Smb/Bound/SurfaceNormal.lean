import Smb.Bound.SurfaceCollision
import Smb.Sim.ExecEq

namespace Smb.Bound.SurfaceTiming
open Smb.Plan Smb.Model.Play Smb.Model.Game Smb.Sim Smb.Exec.Game SpeedLink SpeedPlay

def preparedRAM (q : Ram) := msPreApply (ctrlInApply q)

structure Mobile (q : Ram) : Prop where
  routine : q 0x0E = 8
  notClimb : ctrlInApply q 0x1D ≠ 3
  mobile : preparedRAM q 0x70B = 0
  states : preparedRAM q 0x1D = 0 ∨ preparedRAM q 0x1D = 1 ∨ preparedRAM q 0x1D = 2
  dry : preparedRAM q 0x704 = 0
  spring : preparedRAM q 0x70E = 0
  speed : preparedRAM q 0x9F + 0x40 < 0x80

theorem pre_eq (w : WideRows) (slot coin : Bool) {q} (h : Mobile q) :
    ctrlPreW (w.gameFns slot coin).d q = preProbe q := by
  let p := preparedRAM q
  have m : p 0x70B = 0 := h.mobile
  have dry : (p.set 0x789 0x18) 0x704 = 0 := h.dry
  have spring : (p.set 0x789 0x18) 0x70E = 0 := h.spring
  have speed : (p.set 0x789 0x18) 0x9F + 0x40 < 0x80 := h.speed
  change relApply (Smb.Exec.Play.scrollApply (ctrl2Apply (movePart _ (if ctrlInApply q 0x1D = 3 then _ else p)))) = _
  rw [ite_eq_right h.notClimb,Smb.Exec.Play.scrollApply_eq]
  change relApply (scrollApply (ctrl2Apply (movePart _ p))) = relApply (scrollApply (ctrl2Apply (mvConc p)))
  congr 3
  rcases h.states with st|st|st
  all_goals change p 0x1D = _ at st
  all_goals simp [movePart,mvConc,m,st,WideRows.gameFns,WideRows.handler,Fns0W.full,Fns0.full,
    dry,spring,speed,Smb.Exec.Play.jumpSwimApply_eq,Smb.Exec.Play.fallingApply_eq]

def postPlayer (q : Ram) := holeApply (bgcApply (preProbe q))
def beforeFlag (q : Ram) := (gfxApply (relApply (postPlayer q))).set 0x41C 0

/-- Branch guards for the concrete routine, the ordinary empty enemy outcome,
idle block objects, the clear flag slot and an idle area parser. -/
structure Normal (w : WideRows) (g : Game) (a b : UInt8) (slot coin : Bool) : Prop where
  active : paused (timersApply (afterPause (toRam g) a b)) = false
  play : inPlay (timersApply (afterPause (toRam g) a b)) = true
  motion : Mobile (controlRam (toRam g) a b)
  collision : bgcOk (preProbe (controlRam (toRam g) a b)) = true
  hole : holeNear (bgcApply (preProbe (controlRam (toRam g) a b))) = true
  task : 3 ≤ postPlayer (controlRam (toRam g) a b) 0x772
  fire : fireNarrow (postPlayer (controlRam (toRam g) a b)) = true
  blocks : let q := controlRam (toRam g) a b
           let e := (w.gameFns slot coin).ctrlE (timersE g.ext (afterPause (toRam g) a b)) (preProbe q)
           blockMTT e = true ∧ blockObjT e = true
  flag : Smb.Exec.Play.flagHere (beforeFlag (controlRam (toRam g) a b)) = false
  clock : gtIdle (beforeFlag (controlRam (toRam g) a b))
  star : starNarrow (beforeFlag (controlRam (toRam g) a b)) = true
  parser : engIdle (beforeFlag (controlRam (toRam g) a b)) = true

def normalGame (w : WideRows) (g : Game) (a b : UInt8) (slot coin : Bool) : Game :=
  let q := controlRam (toRam g) a b
  let e := timersE g.ext (afterPause (toRam g) a b)
  let F := w.gameFns slot coin
  ⟨canon (normalEnd q), F.engEndE (F.ctrlE e (preProbe q)) (beforeFlag q)⟩

theorem normal_next {w g btn a b slot coin} (pad : (a,b) ∈ pads (toRam g) btn)
    (n : Normal w g a b slot coin) :
    Outcome.next (normalGame w g a b slot coin) (cost (toRam g)) ∈ relStep w g btn := by
  let F := w.gameFns slot coin
  let q := controlRam (toRam g) a b
  let e := timersE g.ext (afterPause (toRam g) a b)
  let z := F.ctrlE e (preProbe q)
  let out := postPlayer q
  let p := gfxApply (relApply out)
  let f := beforeFlag q
  apply wide_next_mem (o := (normalEnd q,F.engEndE z f)) pad slot coin
  change _ ∈ tailOutW F e (timersApply (afterPause (toRam g) a b))
  simp only [tailOutW,n.active,n.play,Bool.false_eq_true,ite_false,ite_true,coreOutW]
  apply List.mem_flatMap.mpr ⟨(out,z),?_,?_⟩
  · change _ ∈ routOutW F e q
    simp only [routOutW,show q 0x0E = 8 from n.motion.routine,ite_true,List.mem_singleton]
    rw [show ctrlPreW F.d q = preProbe q from pre_eq w slot coin n.motion]
    change (holeApply (bgcApply (preProbe q)),z) = (_,z)
    congr 1
    simp [F,WideRows.gameFns,WideRows.handler,Fns0W.full,Fns0.full,Smb.Exec.Play.bgcApply_eq,
      Smb.Exec.Play.bgcOk_eq,n.collision,n.hole,q]
  · simp only [tailEngW,show 3 ≤ out 0x772 from n.task,ite_true]
    apply List.mem_flatMap.mpr ⟨(out,z),?_,?_⟩
    · change _ ∈ (if fireNarrow out = true then [(out,z)] else _)
      simp [show fireNarrow out = true from n.fire]
    unfold engineOutW
    apply List.mem_flatMap.mpr ⟨(out,z),?_,?_⟩
    · change _ ∈ loopOuts z out ++ _ ++ _
      exact List.mem_append_left _ (List.mem_append_left _ (.head _))
    apply List.mem_flatMap.mpr ⟨(p,z),?_,?_⟩
    · change _ ∈ (if blockMTT z = true then [(p,z)] else _)
      simp [show blockMTT z = true from n.blocks.1]
    apply List.mem_flatMap.mpr ⟨(p,z),?_,?_⟩
    · change _ ∈ (if blockObjT z = true then [(p,z)] else _)
      simp [show blockObjT z = true from n.blocks.2]
    apply List.mem_flatMap.mpr ⟨(f,z),?_,?_⟩
    · change _ ∈ [(w.rom.d.full.flag f,z),_]
      simp [Fns0.full,show Smb.Exec.Play.flagHere f = false from n.flag]
    have tm : F.d.gameTimer f = f := ite_eq_left n.clock
    have sr : F.d.star f = f := ite_eq_left n.star
    have en : F.d.engEnd f = engIdleApply f := ite_eq_left n.parser
    simp only [tm,sr,en,List.mem_singleton]
    rfl

theorem canon_hc {r : Ram} {v : Game} (cg : v.ram = canon r)
    (mode : r 0x770 = 1) (task : r 0x772 = 3) : hc (toRam v) = hc r := by
  apply hc_frame
  intro i key
  apply toRam_eq_of_canon cg
  rcases key with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst i <;>
    simp only [track,mode,task] <;> rfl

/-- Extend a charged path by the actual concrete outcome, including the
ROM's chosen wall push and blink. No horizontal postcondition is assumed. -/
theorem extend_normal {w g₀ g n btn a b slot coin} (path : RegionPath w g₀ n g)
    (start : J (toRam g₀)) (world : leftL (toRam g) < 0xFF00)
    (pad : (a,b) ∈ pads (toRam g) btn) (row : Normal w g a b slot coin)
    (active : afterPause (toRam g) a b 0x776 &&& 1 = 0)
    (spring : controlRam (toRam g) a b 0x70E = 0)
    (mode : normalEnd (controlRam (toRam g) a b) 0x770 = 1)
    (task : normalEnd (controlRam (toRam g) a b) 0x772 = 3) :
    ∃ v, Outcome.next v (cost (toRam g)) ∈ relStep w g btn ∧
      RegionPath w g₀ (n+cost (toRam g)) v ∧
      hc (toRam v) = hc (normalEnd (controlRam (toRam g) a b)) := by
  have mem := normal_next pad row
  let v := normalGame w g a b slot coin
  have eq : hc (toRam v) = _ := canon_hc (v := v) rfl mode task
  have j := (charged_progress path start).2
  have step := normalEnd_step (pause_cells (toRam g) a b) active (core_cells _) spring j
  have concrete : HStepK .move (toRam g) (toRam v) := by
    obtain ⟨s,d,l,z,i,k,sp,bk,he⟩ := step
    exact ⟨s,d,l,z,i,k,sp,bk,eq.trans he⟩
  exact ⟨v,mem,.snoc path mem (.collision _ concrete) world,eq⟩

#print axioms extend_normal
end Smb.Bound.SurfaceTiming
