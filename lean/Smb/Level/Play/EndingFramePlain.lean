import Smb.Level.Play.EndingModes

/-! # The checks of the frames without a star flag, and of all starts (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem plain_frame : passing.frameOk endHints earlyStart earlyMode (cutsOf earlyJoints) = true := by native_decide
theorem idle_frame : passing.frameOk endHints idleStart idleMode (cutsOf idleJoints) = true := by native_decide
/-- `$B2EE` counts `$746` up only from 0, so the cell is split there as well as A. -/
theorem after_frame : passing.frameOk (endHints ++ "splitcr 746 b2e9 b2f1\n") afterStart idleMode (cutsOf afterJoints) = true := by native_decide

theorem plain_start : passing.startOk (watched earlyStart earlyMode) = true := by native_decide
theorem idle_start : passing.startOk (watched idleStart idleMode) = true := by native_decide
theorem after_start : passing.startOk (watched afterStart idleMode) = true := by native_decide

def allKinds : List EndKind := [.early, .digit, .points, .top, .raise, .last, .wait]
theorem kind_start : (allSlots.all fun k => allKinds.all fun d => passing.startOk (watched (d.start k) (d.mode k))) = true := by native_decide

end Smb.Level.Play
