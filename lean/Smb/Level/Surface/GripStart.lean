import Smb.Level.Surface.GripKit

/-! # A frame of normal control in `last`, at any size: the cuts of the first half -/
namespace Smb.Level.Surface.Grip
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Surface.Halt (lastKit moveS)

/-- The push, which only finds him in normal control or on his way down a pipe, so not at the pole. -/
def shoveG : Joint last := guardJoint (shoveJoint last lastKit.lim lastKit.push) 0x0E [3, 8]
/-- As `sightHead`, with the pole in front of the push. -/
def head : List (Station last) :=
  (.must, pauseJoint last lastKit.lim, sightWait) :: (.gate, coolJoint last last_cool, sightWait) :: (.must, lastKit.incJ, sightWait) :: (.each, moveS, withMore [0x755] (lockHolds (moving []))) ::
    [(.opt, lastKit.aim, withMore [0x755] (lockHolds (moving []))), (.opt, lastKit.sink, withMore [0x755] (lockHolds (moving []))), (.opt, gripJ, gripped),
      (.opt, shoveG, withMore [0x755] (lockHolds (pushed []))), (.opt, holeJoint last lastKit.lim last_hole, withMore [0x755] (lockEnds (pushed [])))]

/-- In front of the frame. -/
def st : Cells := st8 ++ [(0x723, .set [0]), (0x746, .set [0])]
def headText : String := nearHints ++ "\ntrack 1d\ntrack 746\ntrack 723\n" ++ pole

/-- The cells of the start. -/
def cells : List UInt16 := 0x746 :: sightWatch
theorem grip_start : last.startOk cells = true := by native_decide
theorem grip_gate : last.gateOk headHints cells = true := by native_decide

end Smb.Level.Surface.Grip
