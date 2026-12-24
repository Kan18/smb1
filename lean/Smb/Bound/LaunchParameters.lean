import Smb.Bound.LaunchAir

namespace Smb.Bound.LaunchMotion
open Smb.Model.Play Smb.Model.Game.BonusCoinLink Smb.Movement

/-- Speed limits and the 16-bit acceleration in the launch and room checks.
They are chosen after the jump decision and before the ground skid test. -/
structure Parameters where
  maxR : UInt8
  maxL : UInt8
  add : UInt16
  deriving DecidableEq

def parameters (lr : UInt8) (b : Bool) (s : S) : Parameters :=
  let cl := speedClass lr b s
  let f := (Movement.tbl3 0xE4 0x98 0xD0 (frictionClass lr b s)).toUInt16
  ⟨Movement.tbl3 0x28 0x18 0x10 cl, Movement.tbl3 0xD8 0xE8 0xF0 cl,
    if s.face != s.move then f <<< 1 else f⟩

def readParameters (r : Ram) : Parameters :=
  ⟨r 0x456,r 0x450,(r 0x701).toUInt16 <<< 8 ||| (r 0x702).toUInt16⟩

theorem parameters_project (r : Ram) (land : r 0x74E ≠ 0) (normal : r 0x0E ≠ 7) :
    readParameters (xPhysApply r) = parameters (r 0x0C) (r 0x0A &&& 0x40 != 0) (tR r).s := by
  have speed : (if r 0x1D ≠ 0 then decide (0x19 ≤ r 0x700)
      else decide (r 0x74E ≠ 0) && r 0x0C == r 0x45 && (r 0x0A &&& 0x40 != 0 || r 0x783 != 0)) =
      running (r 0x0C) (r 0x0A &&& 0x40 != 0) (tR r).s := by
    by_cases e : r 0x1D = 0 <;> simp [running,tR,e,land] <;> rfl
  simp (config := {decide := true}) only [readParameters,parameters,xPhysApply,Ram.set,ite_true,ite_false,
    xPhysics,xPhysInOf,speedClass,frictionClass]
  rw [speed]
  simp only [land,normal,and_false,ite_false]
  generalize running (r 0x0C) (r 0x0A &&& 0x40 != 0) (tR r).s = on
  cases on <;> by_cases anim : r 0x703 ≠ 0 <;> by_cases fast : 0x21 ≤ r 0x700 <;>
    by_cases back : r 0x33 = r 0x45 <;>
    simp (config := {decide := true}) only [tR,anim,fast,back,land,normal,ne_eq,bne_iff_ne,
      Smb.Model.Play.tbl3,Movement.tbl3, Bool.or_eq_true,decide_eq_true_eq,
      or_true,or_false,false_or,true_or,ite_true,ite_false,not_true_eq_false,not_false_eq_true,
      decide_true,decide_false,Bool.false_eq_true, true_and, and_true, and_false] <;> rfl

theorem parameters_cap (lr : UInt8) (b : Bool) (s : S) : (parameters lr b s).maxR < 0x80 := by
  dsimp [parameters,speedClass]
  cases running lr b s <;> decide

#print axioms parameters_project
end Smb.Bound.LaunchMotion
