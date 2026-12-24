import Smb.Level.Play.LockKit

/-!
# `$755` in a frame of normal control at any size: up to the enemies

The first half of the frame of `LockKit`, with `$755` held. The second half and `Area.SightChecks` are in `SightEnd`.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Level.Room (lowerCases)

/-- The mode, with some more cells held. -/
def withMore (l : List UInt16) (m : Follow) : Follow := { m with held := l ++ m.held }
def withAll {A : Area} (l : List UInt16) (js : List (Station A)) : List (Station A) := js.map fun j => (j.1, j.2.1, withMore l j.2.2)

def sightWait : Follow := withMore [0x755] (lockHolds waiting)
def sightWatch : List UInt16 := 0x755 :: lockCells

section
variable {A : Area} {s0 top : Nat} (k : A.Kit s0 top) (hc : A.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true)
  (hh : A.puts holeCells = true)
/-- The stations of `lockHead`, with `$755`. -/
def Area.Kit.sightHead : List (Station A) :=
  (.must, pauseJoint A k.lim, sightWait) :: (.gate, coolJoint A hc, sightWait) :: (.must, k.incJ, sightWait) :: (.each, k.moveJ, withMore [0x755] (lockHolds (moving []))) ::
    withAll [0x755] [(.opt, k.aim, lockHolds (moving [])), (.opt, k.sink, lockHolds (moving [])), (.opt, shoveJoint A k.lim k.push, lockHolds (pushed [])),
      (.opt, holeJoint A k.lim hh, lockEnds (pushed []))]
end

end Smb.Level.Play
