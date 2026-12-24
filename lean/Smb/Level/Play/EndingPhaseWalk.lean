import Smb.Level.Play.EndingPhaseCuts

/-! # A frame of the ending is paused, or it moves `$77F`: the check while Mario is on his way -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem going_frame : passing.frameOk goingHints goingSt resting (cutsOf goingJoints) = true := by native_decide

end Smb.Level.Play
