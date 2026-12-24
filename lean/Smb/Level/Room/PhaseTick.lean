import Smb.Level.Room.Kept
import Smb.Level.Room.CalmArea
import Smb.Level.Play.ClockPhased

/-! # The timers' loop as a cut of the bonus room's frame: `$77F` moves and `$09` goes up -/
namespace Smb.Level.Room
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- `keptRoom` without the instruction that leaves the level: in normal control a frame does not get to it. -/
def phaseRoom : Area := { keptRoom with leaves := [] }
theorem phaseRoom_spec : phaseRoom.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem phaseRoom_ext : phaseRoom.ext.size = 0 := by native_decide

theorem kept_phases : phaseRoom.casesOk (frameHints ++ "\ntrack 77f\n") 0x8100 0x8119 0xFC clockRanges phaseCases = true := by native_decide
theorem kept_limits : phaseRoom.limitsOk = true := by native_decide
theorem kept_tocks : phaseRoom.puts tockCells = true := by native_decide

def roomTick : Joint phaseRoom := (phaseJointIn phaseRoom kept_phases).seq (incJoint phaseRoom kept_limits kept_tocks) fun _ => trivial
def tickState : Cells := [(0x0E, .set [8]), (0x747, .set [0])]
def heldWatch : Follow := { held := [0x77F, 0x09] ++ followedHead.held }
/-- The pause test is a cut of its own: behind it `$776` is one value. -/
def roomJoints : List (Joint phaseRoom × Follow) := [(pauseJoint phaseRoom kept_limits, heldWatch), (roomTick, phaseWatch)]

theorem tick_start : phaseRoom.startOk (Smb.Level.Play.watched tickState heldWatch) = true := by native_decide

set_option maxRecDepth 100000 in
theorem tick_frame : phaseRoom.frameOk (frameHints ++ "\ntrack 77f\ntrack 747\ntrack 776\nsplitcr 776 80f0 8178\n") tickState heldWatch
    (cutsOf roomJoints) = true := by native_decide

end Smb.Level.Room
