import Smb.Bound.LaunchPrepared
import Smb.Model.Game.BonusFrameA

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement Smb.Sim
open Smb.Model.Game.BonusFrame (withA)
open Smb.Routine.BonusBufSub (preT)

def terrainTimers (t : T) : T := {t with
  s := {t.s with t783 := if t.s.t783 != 0 then t.s.t783 - 1 else 0},
  t784 := if t.t784 != 0 then t.t784 - 1 else 0}

private def directed (t : T) := {t with s := setMove t.s}

private theorem direction_fall (t : T) : directed (tFall t) = tFall (directed t) := by
  unfold directed tFall setMove
  by_cases air : t.s.st = 0 <;> by_cases still : t.s.v = 0 <;>
    simp only [beq_iff_eq,bne_iff_ne,ne_eq,air,still,not_true_eq_false,not_false_eq_true,ite_true,ite_false] <;> rfl

private theorem tFriction_fields (lr jl mr ml : UInt8) (add : UInt16) (s : S) :
    (tFriction lr jl mr ml add s).prevA = s.prevA := by
  unfold tFriction; dsimp only; repeat' first | rfl | split

private theorem routine_A (raw lr a : UInt8) (i : In) (s : S) :
    (routine raw lr a i s).prevA = s.prevA := by
  unfold routine skid; dsimp only; repeat' first | rfl | split

private theorem timer_jump (lr a : UInt8) (b : Bool) (s : S) :
    let j := Movement.jumpStart a s
    (timerSet lr b j).st = j.st ∧ (timerSet lr b j).vy = j.vy ∧ (timerSet lr b j).prevA = s.prevA := by
  unfold timerSet Movement.jumpStart; dsimp only; repeat' first | exact ⟨rfl,rfl,rfl⟩ | split

private theorem admissible_jump (a : UInt8) (s : S) (states : s.st = 0 ∨ s.st = 1 ∨ s.st = 2)
    (range : s.vy + 0x40 < 0x80) :
    let j := Movement.jumpStart a s
    (j.st = 0 ∨ j.st = 1 ∨ j.st = 2) ∧ j.vy + 0x40 < 0x80 := by
  unfold Movement.jumpStart
  split
  · refine ⟨Or.inr (Or.inl rfl),?_⟩
    dsimp only
    generalize Movement.jumpClass s.abs = c
    rcases c with _ | _ | _ | _ | k <;> simp only [Movement.tbl5] <;> decide
  · exact ⟨states,range⟩

private theorem fall_A (t : T) : (tFall t).s.prevA = t.s.prevA := by
  unfold tFall; dsimp only; split <;> rfl

private theorem direction_A (s : S) : (setMove s).prevA = s.prevA := by
  unfold setMove; split <;> rfl

private theorem direction_v (s : S) : (setMove s).v = s.v := by
  unfold setMove; split <;> rfl

private theorem end_A (src : T) (f : S) :
    (tFall {src with s := setMove f, pos := advance src.pos f.v}).s.prevA = f.prevA :=
  Eq.trans (b := (setMove f).prevA)
    (fall_A {src with s := setMove f, pos := advance src.pos f.v}) (direction_A f)

@[irreducible] private def timedSpeed (i : In) (t : T) : S :=
  let lr := effectiveLR i t.s
  let j := Movement.jumpStart (heldA i) t.s
  let q := parameters lr i.b j
  let s := routine (rawLR i) lr (heldA i) i (timerSet lr i.b j)
  tFriction lr (lr &&& t.coll) q.maxR q.maxL q.add s

@[irreducible] private def finishTerrain (t : T) (f : S) := tFall {t with s := setMove f, pos := advance t.pos f.v}

private def finishDirected (t : T) (f : S) :=
  tFall {t with s := setMove f, pos := advance t.pos (setMove f).v}

private theorem directed_eq (t : T) (f : S) : finishDirected t f = finishTerrain t f := by
  unfold finishDirected finishTerrain
  rw [direction_v]

private theorem faithful_timed (i : In) (t : T) :
    preT i t = withA (finishTerrain (terrainTimers t) (timedSpeed i (terrainTimers t))) (heldA i) := by
  have raw : preT i t = withA (finishDirected (terrainTimers t) (timedSpeed i (terrainTimers t))) (heldA i) := by
    unfold timedSpeed
    dsimp only [preT,withA,finishDirected,terrainTimers,effectiveLR,rawLR,heldA,parameters,advance]
    all_goals generalize tFriction _ _ _ _ _ _ = f
    all_goals rfl
  exact raw.trans (congrArg (fun v => withA v (heldA i)) (directed_eq _ _))

private theorem finish_A (u : T) (f : S) : (finishTerrain u f).s.prevA = f.prevA := by
  unfold finishTerrain; exact end_A u f

private theorem restore (last projected : T) (a old : UInt8)
    (model : projected = withA last a) (saved : last.s.prevA = old) : last = withA projected old := by
  rw [model,←saved]; rfl

private theorem finish_eq (i : In) (t u : T) (timed : u = terrainTimers t)
    (oldA : (timedSpeed i u).prevA = t.s.prevA) :
    finishTerrain u (timedSpeed i u) = withA (preT i t) t.s.prevA := by
  subst u
  exact restore _ _ _ _ (faithful_timed i t)
    (Eq.trans (b := (timedSpeed i (terrainTimers t)).prevA) (finish_A _ _) oldA)

/-- The game's movement routine computed on post-timer RAM. No collision,
scroll or write to the saved A/B byte has yet taken place. -/
def controlMotion (F : Fns0) (r : Ram) := ctrl2Apply (movePart F.full (prepared r))

set_option maxHeartbeats 1400000 in
/-- Current motion versus the original faithful side-pipe search, before
scrolling. The previous-A value is read at the cartridge's own phase. -/
theorem to_preT (F : Fns0) (r : Ram) (t : T) (timed : tR r = terrainTimers t)
    (engine : r 0x0E = 8) (land : r 0x74E ≠ 0) (dry : r 0x704 = 0) (spring : r 0x70E = 0)
    (mobile : r 0x70B = 0) (states : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2)
    (vy : r 0x9F + 0x40 < 0x80) :
    let i := padInput (r 0x6FC) (r 0x783 != 0)
    tR (controlMotion F r) = withA (preT i t) t.s.prevA := by
  let i := padInput (r 0x6FC) (r 0x783 != 0)
  let lr := effectiveLR i (tR r).s
  let j := jumpState r i
  let p := prepared r
  obtain ⟨proj,pars⟩ := prepared_project r engine land dry spring
  have pr : tR p = {tR r with s := speedState r i} := proj
  have par : readParameters p = parameters lr i.b j := pars
  have st : p 0x1D = (speedState r i).st := congrArg (fun t : T => t.s.st) pr
  have vel : p 0x9F = (speedState r i).vy := congrArg (fun t : T => t.s.vy) pr
  obtain ⟨s0,v0,prev⟩ := timer_jump lr (heldA i) i.b (tR r).s
  change (speedState r i).st = j.st at s0
  change (speedState r i).vy = j.vy at v0
  have jgood : (j.st = 0 ∨ j.st = 1 ∨ j.st = 2) ∧ j.vy + 0x40 < 0x80 := admissible_jump (heldA i) (tR r).s states vy
  have state : p 0x1D = 0 ∨ p 0x1D = 1 ∨ p 0x1D = 2 := by rw [st,s0]; exact jgood.1
  have range : p 0x9F + 0x40 < 0x80 := by rw [vel,v0]; exact jgood.2
  have cap : p 0x456 < 0x80 := by
    change (readParameters p).maxR < 0x80
    rw [par]; exact parameters_cap _ _ _
  have raw (a : UInt16) (ha : a ∈ ([0x0E,0x704,0x70E,0x70B] : List UInt16)) : p a = r a := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;>
      exact (prepared_carried r _ (by decide)).trans (ctrl_frame _ _ (by decide) (by decide) (by decide) (by decide))
  have moved := movePart_project F p ((raw _ (by decide)).trans mobile) state ((raw _ (by decide)).trans dry)
    ((raw _ (by decide)).trans spring) ((raw _ (by decide)).trans engine) range cap
  obtain ⟨saved,ab,b,directions⟩ := ctrl_inputs r engine land
  have pjoy : p 0x6FC = r 0x6FC := (prepared_carried r _ (by decide)).trans saved
  have plr : p 0x0C = lr := (prepared_carried r _ (by decide)).trans directions
  have pa : p 0x0A &&& 0x80 = heldA i := by rw [show p 0x0A = _ from prepared_carried r 0x0A (by decide)]; exact ab
  have stage := routine_project p (r 0x6FC) i lr rfl pjoy plr pa
  let q := parameters lr i.b j
  let s := routine (rawLR i) lr (heldA i) i (speedState r i)
  let f := tFriction lr (lr &&& (tR r).coll) q.maxR q.maxL q.add s
  have friction : rowFriction p (routineState p) = f := by
    change tFriction (p 0x0C) (p 0x0C &&& (tR p).coll) (readParameters p).maxR
      (readParameters p).maxL (readParameters p).add _ = _
    rw [stage,par,plr,pr]
  let endT := finishTerrain (tR r) f
  have endEq : tR (controlMotion F r) = endT := by
    change tR (ctrl2Apply (movePart F.full p)) = _
    rw [direction_project,moved]
    change directed (tFall _) = _
    rw [direction_fall]
    dsimp only [directed]
    rw [friction,pr]
    unfold endT finishTerrain; rfl
  have aF : f.prevA = t.s.prevA := by
    apply (tFriction_fields ..).trans
    apply (routine_A ..).trans
    have prev0 := congrArg (fun u : T => u.s.prevA) timed
    change (tR r).s.prevA = t.s.prevA at prev0
    exact prev.trans prev0
  have endSpeed : f = timedSpeed i (tR r) := by unfold timedSpeed; rfl
  rw [endSpeed] at aF
  have send : endT = finishTerrain (tR r) (timedSpeed i (tR r)) := congrArg (finishTerrain (tR r)) endSpeed
  exact endEq.trans (send.trans (finish_eq i t (tR r) timed aF))

#print axioms to_preT
end Smb.Bound.LaunchMotion
