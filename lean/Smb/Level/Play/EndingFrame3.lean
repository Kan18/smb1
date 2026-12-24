import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 3 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame3 : passing.frameOk endHints (EndKind.early.start 3) (EndKind.early.mode 3) (cutsOf (EndKind.early.joints 3)) = true := by native_decide
theorem digit_frame3 : passing.frameOk endHints (EndKind.digit.start 3) (EndKind.digit.mode 3) (cutsOf (EndKind.digit.joints 3)) = true := by native_decide
theorem points_frame3 : passing.frameOk endHints (EndKind.points.start 3) (EndKind.points.mode 3) (cutsOf (EndKind.points.joints 3)) = true := by native_decide
theorem top_frame3 : passing.frameOk endHints (EndKind.top.start 3) (EndKind.top.mode 3) (cutsOf (EndKind.top.joints 3)) = true := by native_decide
theorem raise_frame3 : passing.frameOk endHints (EndKind.raise.start 3) (EndKind.raise.mode 3) (cutsOf (EndKind.raise.joints 3)) = true := by native_decide
theorem last_frame3 : passing.frameOk endHints (EndKind.last.start 3) (EndKind.last.mode 3) (cutsOf (EndKind.last.joints 3)) = true := by native_decide
theorem wait_frame3 : passing.frameOk endHints (EndKind.wait.start 3) (EndKind.wait.mode 3) (cutsOf (EndKind.wait.joints 3)) = true := by native_decide

end Smb.Level.Play
