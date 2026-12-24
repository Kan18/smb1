import Smb.Level.Room.DescentChecks
import Smb.Level.Play.ClockPhase

/-!
# `$77F` on the way down the bonus pipe: the cuts, and the checks up to the enemies

As `DescentChecks`, with `$747` (0), `$77F` and `$753` followed too, and a cut at the timers' loop `$8100`. A frame that does not get there is
paused. The check of a frame's second half is in `PhaseTail`.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- Besides the clock's two cells: whose turn it is. -/
def clockTwo : List UInt16 := [0x747, 0x77F, 0x753]
def timing : Follow := { held := going.held ++ clockTwo }
def timingLast : Follow := { held := untouched ++ clockTwo }
def notFrozen : Cells := [(0x747, .set [0])]

theorem descent_phase : descent.casesOk (clockHints ++ "\ntrack 77f\n") 0x8100 0x8119 0xFC clockRanges phaseCases = true := by native_decide
theorem descent_keeps_two : descent.loadKeeps (0x6DE :: untouched ++ clockTwo) = true := by native_decide

def descentPhaseJ : Joint descent := phaseJointIn descent descent_phase

def timingLoadJ : Joint descent :=
  loadJointIn descent descent_limits (fun _ => True)
    (fun r _ => ⟨_, descent_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads descent_loader)
    (0x6DE :: untouched ++ clockTwo) descent_keeps_two

/-- A frame that is not the last, up to the enemies. -/
def timingHead : List (Station descent) :=
  [(.must, pauseJoint descent descent_limits, timing), (.gate, descentPhaseJ, timing), (.must, markJointAt descent descent_limits 0x8175, timing),
    (.opt, scrollJoint descent descent_limits descent_scroll, timing), (.must, countJoint descent descent_limits descent_count descent_counts, timing)]
def timingTail : List (Station descent) := [(.must, timingLoadJ, timing)]

/-- The last frame, up to `$B218`. -/
def timingLastHead : List (Station descent) :=
  [(.must, pauseJoint descent descent_limits, timing), (.gate, descentPhaseJ, timingLast), (.must, markJointAt descent descent_limits 0x8175, timingLast),
    (.opt, scrollJoint descent descent_limits descent_scroll, timingLast)]

def phaseHints : String := descentHead ++ "\ntrack 77f\ntrack 747\n"

theorem timing_start : descent.startOk timing.held = true := by native_decide
theorem timing_gate : descent.gateOk phaseHints timing.held = true := by native_decide
theorem timing_head : descent.tripOk phaseHints (some (0xAEF6, lastGoing)) none timing (cuts2 timingHead) [gateBox (stGoing ++ notFrozen)] [] = true := by
  native_decide
theorem timing_lastHead : descent.tripOk phaseHints (some (0xB218, lastDown)) none timing (cuts2 timingLastHead) [gateBox (stLastGo ++ notFrozen)] [] = true := by
  native_decide

end Smb.Level.Room
