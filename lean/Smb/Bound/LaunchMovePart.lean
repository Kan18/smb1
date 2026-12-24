import Smb.Bound.LaunchParameters
import Smb.Sim.ExecEq

/-! Terrain state at the real movePart/ctrl2 boundary, including the stored
movement direction and the signed horizontal displacement. -/
namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement Smb.Sim

def routineState (r : Ram) : S :=
  let s := (tR r).s
  if r 0x1D = 0 then skid (r 0x6FC &&& 0x7F) (r 0x0C) s
  else if r 0x1D = 1 ∧ airFall r = false then s else {s with g := s.gfall}

def movedTerrain (r : Ram) : T :=
  let t := tR r
  let s := rowFriction r (routineState r)
  tFall {t with s, pos := advance t.pos s.v}

private theorem fric_state (r : Ram) (s : S) : (rowFriction r s).st = s.st := by
  unfold rowFriction tFriction
  dsimp only
  repeat' first | rfl | split

private theorem skid_state (mask lr : UInt8) (s : S) : (skid mask lr s).st = s.st := by
  unfold skid
  dsimp only
  repeat' first | rfl | split

private theorem air_forced (r : Ram) (v : UInt8) (air : r 0x1D ≠ 0) (spring : r 0x70E = 0)
    (engine : r 0x0E ≠ 0x0B) (range : r 0x9F + 0x40 < 0x80) (cap : r 0x456 < 0x80) :
    let s := rowFriction r {(tR r).s with g := v}
    tR (airApply (r.set 0x709 v)) = tFall {tR r with s, pos := advance (tR r).pos s.v} :=
  air_project (r.set 0x709 v) air spring engine range cap

/-- No live open movement callback is assumed. The table's three state
branches select the game's ground, jumping, or falling routine. -/
theorem movePart_project (F : Fns0) (r : Ram) (moving : r 0x70B = 0)
    (state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (dry : r 0x704 = 0)
    (spring : r 0x70E = 0) (engine : r 0x0E = 8) (range : r 0x9F + 0x40 < 0x80)
    (cap : r 0x456 < 0x80) : tR (movePart F.full r) = movedTerrain r := by
  let p := r.set 0x789 0x18
  have eng : p 0x0E ≠ 0x0B := by change r 0x0E ≠ _; rw [engine]; decide
  have js : p 0x70E = 0 := spring
  have vr : p 0x9F + 0x40 < 0x80 := range
  have land : p 0x704 = 0 := dry
  simp only [movePart,moving,ne_self_iff_false,ite_false]
  rcases state with g|j|f
  · rw [if_pos g]
    have ground := ground_project p (show p 0x1D = 0 from g) js (show p 0x456 < 0x80 from cap)
    rw [ground]
    simp only [movedTerrain,routineState,if_pos g]
    have gs : (rowFriction r (skid (r 0x6FC &&& 0x7F) (r 0x0C) (tR r).s)).st = 0 :=
      (fric_state ..).trans ((skid_state ..).trans g)
    unfold tFall; simp only [gs,bne_self_eq_false,Bool.false_eq_true,ite_false]; rfl
  · have nz : r 0x1D ≠ 0 := by rw [j]; decide
    simp only [if_neg nz,if_pos j]
    change tR (if p 0x70E = 0 ∧ p 0x9F + 0x40 < 0x80 ∧ p 0x704 = 0 then
      Smb.Exec.Play.jumpSwimApply p else F.jumpSwim p) = _
    rw [if_pos ⟨js,vr,land⟩,Smb.Exec.Play.jumpSwimApply_eq]
    unfold jumpSwimApply jsPreApply
    cases af : airFall p
    · simp only [af,Bool.false_eq_true,ite_false]
      rw [air_project p (show p 0x1D ≠ 0 from nz) js eng vr cap]
      have rr : airFall r = false := af
      simp only [movedTerrain,routineState,if_neg nz,j,rr,and_self,ite_true]; rfl
    · simp only [af,ite_true]
      rw [air_forced p _ (show p 0x1D ≠ 0 from nz) js eng vr cap]
      have rr : airFall r = true := af
      simp only [movedTerrain,routineState,if_neg nz,j,rr,Bool.true_eq_false,and_false,ite_false]; rfl
  · have nz : r 0x1D ≠ 0 := by rw [f]; decide
    have nj : r 0x1D ≠ 1 := by rw [f]; decide
    simp only [if_neg nz,if_neg nj,if_pos f]
    change tR (if p 0x70E = 0 ∧ p 0x9F + 0x40 < 0x80 then Smb.Exec.Play.fallingApply p else F.falling p) = _
    rw [if_pos ⟨js,vr⟩,Smb.Exec.Play.fallingApply_eq]
    unfold fallingApply
    rw [air_forced p _ (show p 0x1D ≠ 0 from nz) js eng vr cap]
    simp only [movedTerrain,routineState,if_neg nz,nj,false_and,ite_false]; rfl

theorem direction_project (r : Ram) :
    tR (ctrl2Apply r) = {tR r with s := setMove (tR r).s} := by
  have bit : (r 0x57 &&& 0x80 == 0) = decide (r 0x57 < 0x80) := by bv_decide
  have unchanged (a : UInt16) (notBox : (a == 0x499) = false) (notDir : (a == 0x45) = false) :
      ctrl2Apply r a = r a := by simp only [ctrl2Apply,notBox,notDir,Bool.false_and,Bool.cond_false]
  have turn : ctrl2Apply r 0x45 = if r 0x57 ≠ 0 then (if r 0x57 < 0x80 then 1 else 2) else r 0x45 := by
    unfold ctrl2Apply
    rw [show ((0x45 : UInt16) == 0x499) = false by decide, beq_self_eq_true,bit]
    simp only [Bool.cond_false,Bool.true_and,bne]
    bv_decide
  by_cases zero : r 0x57 = 0
  all_goals simp (disch := decide) only [tR,setMove,unchanged,turn,bne_iff_ne,ne_eq,zero,
    not_true_eq_false, not_false_eq_true,ite_true,ite_false,T.mk.injEq,S.mk.injEq,and_true,true_and]
  all_goals bv_decide

#print axioms movePart_project
end Smb.Bound.LaunchMotion
