import Smb.Level.Play.EndingPhaseCuts

/-! # A frame of the ending is paused, or it moves `$77F`: the check once Mario has arrived, but for the frames that turn the timer into points -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem arrived_frame : passing.frameOk arrivedHints (endSt [0, 1, 3, 4]) resting (cutsOf arrivedJoints) = true := by native_decide

end Smb.Level.Play
