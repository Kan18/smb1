import Smb.Level.Surface.UnitTrailTimeA
import Smb.Level.Surface.SoleLands
import Smb.Level.Surface.UnitFrame

/-! # The rows at his feet and his head, from the start of a frame to his routine: the checks

`low`: rows 9 and 10, and the floor of row 11, as `Bare` and `Soled` read them. The three checks are those of `UnitTrailTimeA` with these cells more. -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def low : List UInt16 := Falling.brows ++ Falling.soles24
/-- Cells `w` followed besides `allT`. -/
def headL (w : List UInt16) : Follow := { held := allT ++ w }
def lowJs (w : List UInt16) : List (Station late) := [(.must, pauseJoint late late_limits, headL w), (.gate, tickJ, headL w), (.must, countJ, headL w)]
def startL (w : List UInt16) : Bool := late.startOk (allT ++ w)
def gateL (w : List UInt16) : Bool := late.gateOk headHints (allT ++ w)
def routineL (w : List UInt16) : Bool := late.tripOk steerR (some (0xB0E9, [steerBox])) none (headL w) (cuts2 (lowJs w)) [gateBox stSteer] []
/-- The timers' loop leaves them alone, and his movement. -/
def outL (w : List UInt16) : Bool := w.all fun a => decide (a < 0x800) && (!inRanges clockRanges a && (!inRanges moveRanges a && a != 9))

/-- What `to_routine_with` asks for the cells `w`. -/
structure Follows (w : List UInt16) : Prop where
  start : startL w = true
  gate : gateL w = true
  head : routineL w = true
  out : outL w = true

theorem low_start : startL low = true := by native_decide
theorem low_gate : gateL low = true := by native_decide
theorem low_routine : routineL low = true := by native_decide
theorem low_out : outL low = true := by native_decide
theorem low_follows : Follows low := ⟨low_start, low_gate, low_routine, low_out⟩

end Smb.Level.Surface.Steer
