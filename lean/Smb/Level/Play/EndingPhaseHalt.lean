import Smb.Level.Play.EndingPhaseCuts

/-! # A frame of the ending is paused, or it moves `$77F`: the check of the first frames with `$747` set -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem halted_frame : passing.frameOk goingHints haltedSt resting (cutsOf haltedJoints) = true := by native_decide

end Smb.Level.Play
