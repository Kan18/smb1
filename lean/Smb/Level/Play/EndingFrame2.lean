import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 2 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame2 : passing.frameOk endHints (EndKind.early.start 2) (EndKind.early.mode 2) (cutsOf (EndKind.early.joints 2)) = true := by native_decide
theorem digit_frame2 : passing.frameOk endHints (EndKind.digit.start 2) (EndKind.digit.mode 2) (cutsOf (EndKind.digit.joints 2)) = true := by native_decide
theorem points_frame2 : passing.frameOk endHints (EndKind.points.start 2) (EndKind.points.mode 2) (cutsOf (EndKind.points.joints 2)) = true := by native_decide
theorem top_frame2 : passing.frameOk endHints (EndKind.top.start 2) (EndKind.top.mode 2) (cutsOf (EndKind.top.joints 2)) = true := by native_decide
theorem raise_frame2 : passing.frameOk endHints (EndKind.raise.start 2) (EndKind.raise.mode 2) (cutsOf (EndKind.raise.joints 2)) = true := by native_decide
theorem last_frame2 : passing.frameOk endHints (EndKind.last.start 2) (EndKind.last.mode 2) (cutsOf (EndKind.last.joints 2)) = true := by native_decide
theorem wait_frame2 : passing.frameOk endHints (EndKind.wait.start 2) (EndKind.wait.mode 2) (cutsOf (EndKind.wait.joints 2)) = true := by native_decide

end Smb.Level.Play
