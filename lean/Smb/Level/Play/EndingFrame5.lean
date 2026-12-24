import Smb.Level.Play.EndingModes

/-! # The checks of the frames with the star flag in slot 5 (see `EndingModes`) -/
namespace Smb.Level.Play
open Smb.Sum
set_option maxRecDepth 100000

theorem early_frame5 : passing.frameOk endHints (EndKind.early.start 5) (EndKind.early.mode 5) (cutsOf (EndKind.early.joints 5)) = true := by native_decide
theorem digit_frame5 : passing.frameOk endHints (EndKind.digit.start 5) (EndKind.digit.mode 5) (cutsOf (EndKind.digit.joints 5)) = true := by native_decide
theorem points_frame5 : passing.frameOk endHints (EndKind.points.start 5) (EndKind.points.mode 5) (cutsOf (EndKind.points.joints 5)) = true := by native_decide
theorem top_frame5 : passing.frameOk endHints (EndKind.top.start 5) (EndKind.top.mode 5) (cutsOf (EndKind.top.joints 5)) = true := by native_decide
theorem raise_frame5 : passing.frameOk endHints (EndKind.raise.start 5) (EndKind.raise.mode 5) (cutsOf (EndKind.raise.joints 5)) = true := by native_decide
theorem last_frame5 : passing.frameOk endHints (EndKind.last.start 5) (EndKind.last.mode 5) (cutsOf (EndKind.last.joints 5)) = true := by native_decide
theorem wait_frame5 : passing.frameOk endHints (EndKind.wait.start 5) (EndKind.wait.mode 5) (cutsOf (EndKind.wait.joints 5)) = true := by native_decide

end Smb.Level.Play
