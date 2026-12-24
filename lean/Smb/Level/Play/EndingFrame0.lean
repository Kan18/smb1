import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 0 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame0 : passing.frameOk endHints (EndKind.early.start 0) (EndKind.early.mode 0) (cutsOf (EndKind.early.joints 0)) = true := by native_decide
theorem digit_frame0 : passing.frameOk endHints (EndKind.digit.start 0) (EndKind.digit.mode 0) (cutsOf (EndKind.digit.joints 0)) = true := by native_decide
theorem points_frame0 : passing.frameOk endHints (EndKind.points.start 0) (EndKind.points.mode 0) (cutsOf (EndKind.points.joints 0)) = true := by native_decide
theorem top_frame0 : passing.frameOk endHints (EndKind.top.start 0) (EndKind.top.mode 0) (cutsOf (EndKind.top.joints 0)) = true := by native_decide
theorem raise_frame0 : passing.frameOk endHints (EndKind.raise.start 0) (EndKind.raise.mode 0) (cutsOf (EndKind.raise.joints 0)) = true := by native_decide
theorem last_frame0 : passing.frameOk endHints (EndKind.last.start 0) (EndKind.last.mode 0) (cutsOf (EndKind.last.joints 0)) = true := by native_decide
theorem wait_frame0 : passing.frameOk endHints (EndKind.wait.start 0) (EndKind.wait.mode 0) (cutsOf (EndKind.wait.joints 0)) = true := by native_decide

end Smb.Level.Play
