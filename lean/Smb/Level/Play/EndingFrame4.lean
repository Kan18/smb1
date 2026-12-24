import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 4 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame4 : passing.frameOk endHints (EndKind.early.start 4) (EndKind.early.mode 4) (cutsOf (EndKind.early.joints 4)) = true := by native_decide
theorem digit_frame4 : passing.frameOk endHints (EndKind.digit.start 4) (EndKind.digit.mode 4) (cutsOf (EndKind.digit.joints 4)) = true := by native_decide
theorem points_frame4 : passing.frameOk endHints (EndKind.points.start 4) (EndKind.points.mode 4) (cutsOf (EndKind.points.joints 4)) = true := by native_decide
theorem top_frame4 : passing.frameOk endHints (EndKind.top.start 4) (EndKind.top.mode 4) (cutsOf (EndKind.top.joints 4)) = true := by native_decide
theorem raise_frame4 : passing.frameOk endHints (EndKind.raise.start 4) (EndKind.raise.mode 4) (cutsOf (EndKind.raise.joints 4)) = true := by native_decide
theorem last_frame4 : passing.frameOk endHints (EndKind.last.start 4) (EndKind.last.mode 4) (cutsOf (EndKind.last.joints 4)) = true := by native_decide
theorem wait_frame4 : passing.frameOk endHints (EndKind.wait.start 4) (EndKind.wait.mode 4) (cutsOf (EndKind.wait.joints 4)) = true := by native_decide

end Smb.Level.Play
