import Smb.Bound.SpeedPlay

/-! Reduction of the model to two acceleration bounds. Unlike its
free stale absolute speed, the byte left over after a stop is still bounded
by the age of the opening. Uses the actual Play functions as in SpeedPlay
and the old Routine/ModelBridge, without a terrain or landing assumption. -/
namespace Smb.Bound.Opening33
open Smb.Model.Play Smb.Sim SpeedLink SpeedPlay

structure X where
  v : UInt8
  f : UInt8
  face : UInt8
  md : UInt8
  xa : UInt8
  rs : UInt8

def readX (r : Ram) : X := ⟨r 0x57,r 0x705,r 0x33,r 0x45,r 0x700,r 0x703⟩

def forward (v : UInt8) : UInt16 := if v < 128 then v.toUInt16 else 0

/-- A change of facing can buy faster acceleration on the following
update. Charge it now. The floor covers arbitrary force and direction at rest. -/
def credit (x : X) : UInt16 :=
  let a := forward x.v * 256 + x.f.toUInt16 + (if x.face = 1 then 0 else 152)
  if a < 559 then 559 else a

def mag (v : UInt8) : UInt8 := if v < 128 then v else 0-v

def stepX (x : X) (st lr area ab timer engine sb coll : UInt8) : X :=
  let p := xPhysics ⟨st,x.xa,area,lr,x.md,ab,timer,x.rs,engine,x.face⟩
  let a := animSpeed x.xa sb x.md x.face x.v x.f x.rs
  let g := st = 0
  let v := if g then a.speed else x.v
  let f := if g then a.mf2 else x.f
  let o := imposeFriction lr coll v f p.frLo p.frHi p.maxR p.maxL
  if ¬g ∧ lr = 0 then x else
  ⟨o.speed,o.mf2,if g ∧ lr ≠ 0 then lr else x.face,
    if g then a.movDir else x.md,o.xAbs,if g then a.runSpeed else x.rs⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem early (x : X) (st lr area ab timer engine sb coll n : UInt8)
    (sm : n ≤ 22) (slow : mag x.v ≤ n) (abs : x.xa ≤ n) (rs : x.rs = 0)
    (dir : 0 < forward x.v → x.md = 1) :
    let y := stepX x st lr area ab timer engine sb coll
    mag y.v ≤ n+2 ∧ y.xa ≤ n+2 ∧ y.rs = 0 ∧ credit y ≤ credit x + 304 := by
  cases x
  simp only [stepX,credit,forward,mag,xPhysics,tbl3,animSpeed,imposeFriction,bne] at *
  bv_decide

theorem late (x : X) (st lr area ab timer engine sb coll : UInt8)
    (ok : speedOk x.v = true) (dir : 0 < forward x.v → x.md = 1) :
    credit (stepX x st lr area ab timer engine sb coll) ≤ credit x + 456 := by
  cases x
  simp only [stepX,credit,forward,speedOk,xPhysics,tbl3,animSpeed,imposeFriction,bne] at *
  bv_decide


def raw (r : Ram) := mvConc (xPhysApply r)

theorem read_raw (r : Ram) :
    readX (raw r) = stepX (readX r) (r 0x1D) (r 0x0C) (r 0x74E) (r 0x0A)
      (r 0x783) (r 0x0E) (r 0x6FC) (r 0x490) := by
  unfold raw mvConc
  have state : (xPhysApply r) 0x1D = r 0x1D := by unfold xPhysApply; rfl
  rw [state]
  by_cases g : r 0x1D = 0
  · simp only [g,ite_true,stepX,not_true_eq_false,false_and,ite_false,true_and]
    unfold onGroundApply
    have lr : ((xPhysApply r).set 0x789 0x18) 0x0C = r 0x0C := by unfold xPhysApply; rfl
    rw [lr]
    by_cases l : r 0x0C = 0 <;> simp only [l,ne_eq,ite_true,ite_false,not_true_eq_false,not_false_eq_true]
    all_goals
      simp (config := {decide := true}) only [readX,mphApply,fricApply,fricOf,animApply,animOf,xPhysApply,xPhysInOf,Ram.set,ite_true,ite_false,g,l]
  · simp only [g,ite_false,stepX,not_false_eq_true,true_and,false_and]
    split
    all_goals first | (unfold jumpSwimApply jsPreApply; split) | unfold fallingApply
    all_goals
      unfold readX airApply gravApply mphApply fricApply fricOf xPhysApply xPhysInOf
      simp (config := {decide := true}) only [Ram.set,ite_true,ite_false]
      by_cases l : r 0x0C = 0 <;> by_cases e : r 0x0E = 0x0B <;> simp only [l,e,ite_true,ite_false,Ram.set] <;> rfl

#print axioms early
#print axioms late
#print axioms read_raw
end Smb.Bound.Opening33
