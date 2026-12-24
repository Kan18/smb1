import Smb.Level.Surface.UnitSteerChecks
import Smb.Level.Surface.LateOwn
import Smb.Level.Pipe.WideLaunch

/-! # With the game timer's digits and `$09`: up to his routine -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def allT : List UInt16 := all ++ 0x09 :: timeCells
def headT : Follow := { held := allT }
/-- `$09` goes up by 1, behind the timers. -/
def countJ : Joint late := Pipe.Wide.tallyJoint late late_limits (by native_decide)
def timeJs : List (Station late) := [(.must, pauseJoint late late_limits, headT), (.gate, tickJ, headT), (.must, countJ, headT)]

set_option maxRecDepth 100000 in
theorem time_start : late.startOk allT = true := by native_decide
set_option maxRecDepth 100000 in
theorem time_gate : late.gateOk headHints allT = true := by native_decide
set_option maxRecDepth 100000 in
theorem time_head : late.tripOk steerR (some (0xB0E9, [steerBox])) none headT (cuts2 timeJs) [gateBox stSteer] [] = true := by native_decide
end Smb.Level.Surface.Steer
