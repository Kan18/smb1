import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 1 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame1 : passing.frameOk endHints (EndKind.early.start 1) (EndKind.early.mode 1) (cutsOf (EndKind.early.joints 1)) = true := by native_decide
theorem digit_frame1 : passing.frameOk endHints (EndKind.digit.start 1) (EndKind.digit.mode 1) (cutsOf (EndKind.digit.joints 1)) = true := by native_decide
theorem points_frame1 : passing.frameOk endHints (EndKind.points.start 1) (EndKind.points.mode 1) (cutsOf (EndKind.points.joints 1)) = true := by native_decide
theorem top_frame1 : passing.frameOk endHints (EndKind.top.start 1) (EndKind.top.mode 1) (cutsOf (EndKind.top.joints 1)) = true := by native_decide
theorem raise_frame1 : passing.frameOk endHints (EndKind.raise.start 1) (EndKind.raise.mode 1) (cutsOf (EndKind.raise.joints 1)) = true := by native_decide
theorem last_frame1 : passing.frameOk endHints (EndKind.last.start 1) (EndKind.last.mode 1) (cutsOf (EndKind.last.joints 1)) = true := by native_decide
theorem wait_frame1 : passing.frameOk endHints (EndKind.wait.start 1) (EndKind.wait.mode 1) (cutsOf (EndKind.wait.joints 1)) = true := by native_decide

end Smb.Level.Play
