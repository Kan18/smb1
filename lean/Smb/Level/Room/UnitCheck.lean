import Smb.Level.Room.PhaseTick

/-! # `tick_frame` with the game timer among the cells that a paused frame of the bonus room leaves alone -/
namespace Smb.Level.Room
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def timerWatch : Follow := { held := [0x77F, 0x09, 0x787, 0x7F8, 0x7F9, 0x7FA] }
/-- The cuts of `roomJoints`; up to the timers' loop the timer is followed. -/
def unitJoints : List (Joint phaseRoom × Follow) := [(pauseJoint phaseRoom kept_limits, timerWatch), (roomTick, phaseWatch)]

theorem unit_start : phaseRoom.startOk (Smb.Level.Play.watched tickState timerWatch) = true := by native_decide

set_option maxRecDepth 100000 in
theorem unit_frame : phaseRoom.frameOk (frameHints ++ "\ntrack 77f\ntrack 747\ntrack 776\nsplitcr 776 80f0 8178\n") tickState timerWatch
    (cutsOf unitJoints) = true := by native_decide

end Smb.Level.Room
