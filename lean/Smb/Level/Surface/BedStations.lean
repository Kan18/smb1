import Smb.Level.Play.SizedFrame

/-!
# The cuts of a head with something given of him behind his routine

`Area.Kit.runsAlt k alts` is `Area.Kit.runs` for normal control, with one of `alts` known behind his routine, and with his height held up to it.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall

section
variable {A : Area} {s0 top : Nat}

/-- His routine, with one of `alts` known behind it, and one of the kit's own. -/
def Area.Kit.altJ (k : A.Kit s0 top) (alts : List Cells) : Joint A :=
  altJoint (moveJointAt A k.lim [8, 0xA] k.move) (k.alts.flatMap fun l => alts.map (· ++ l))

/-- His height, held up to his routine besides what `waiting` holds. -/
def heightCells : List UInt16 := [0xCE, 0xB5, 0x416, 0x709]
/-- `waiting`, and his height is held. -/
def poised : Follow := { held := waiting.held ++ heightCells }
def poisedCells : List UInt16 := allCells ++ heightCells

/-- `Area.Kit.runs` with `poised` up to his routine, and `altJ`. -/
def Area.Kit.runsAlt (k : A.Kit s0 top) (alts : List Cells) : List (Station A) :=
  [(.must, pauseJoint A k.lim, poised), (.gate, k.incJ, poised), (.each, k.altJ alts, moving []), (.opt, k.aim, moving []),
    (.opt, k.sink, moving []), (.opt, pushJoint A k.lim k.push, pushed [])]

end
end Smb.Level.Play
