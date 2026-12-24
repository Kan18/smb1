import Smb.Level.Room.SideChecks
import Smb.Level.Room.PhaseHead

/-!
# `$77F` on the way into the side pipe: the cuts, and the checks up to the enemies

As `SideChecks`, with `$747` (0) and `$77F` followed too, and a cut at the timers' loop `$8100`, as in `PhaseHead`. A frame that does
not get there is paused. The check of a frame's second half is in `SidePhaseTail`.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def pacing : Follow := { held := walking.held ++ [0x747, 0x77F] }
def pacingLast : Follow := { held := shutting.held ++ [0x747, 0x77F] }
def sidePhaseHints : String := sideHints ++ "\ntrack 77f\ntrack 747\n"

theorem aside_phase : aside.casesOk (clockHints ++ "\ntrack 77f\n") 0x8100 0x8119 0xFC clockRanges phaseCases = true := by native_decide
def asidePhaseJ : Joint aside := phaseJointIn aside aside_phase

/-- A frame that is not the last, up to the enemies. -/
def pacingHead : List (Station aside) :=
  [(.must, pauseJoint aside aside_limits, pacing), (.gate, asidePhaseJ, pacing), (.must, markJointAt aside aside_limits 0x8175, pacing),
    (.must, sideJoint aside aside_limits aside_count, pacing)]
/-- The last frame, up to `$B218`. -/
def pacingLastHead : List (Station aside) :=
  [(.must, pauseJoint aside aside_limits, pacing), (.gate, asidePhaseJ, pacingLast), (.must, markJointAt aside aside_limits 0x8175, pacingLast)]

theorem pacing_start : aside.startOk pacing.held = true := by native_decide
theorem pacing_gate : aside.gateOk sidePhaseHints pacing.held = true := by native_decide
theorem pacing_headLow : aside.tripOk sidePhaseHints (some (0xAEF6, lastGoing)) none pacing (cuts2 pacingHead) [gateBox (stLow ++ notFrozen)] [] = true := by
  native_decide
theorem pacing_headHigh : aside.tripOk sidePhaseHints (some (0xAEF6, lastGoing)) none pacing (cuts2 pacingHead) [gateBox (stHigh ++ notFrozen)] [] = true := by
  native_decide
theorem pacing_lastHead : aside.tripOk sidePhaseHints (some (0xB218, sideDown)) none pacing (cuts2 pacingLastHead) [gateBox (stLastGo ++ notFrozen)] [] = true := by
  native_decide

end Smb.Level.Room
