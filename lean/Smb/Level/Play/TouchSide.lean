import Smb.Level.Play.TouchFeet

/-! # A hurt Mario's collision from his sides (`$DD5E`) to `$B15D`, on any map: the last two stations of `hit_ok`. A check for `TouchTail`. -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle Smb.Abs

set_option maxRecDepth 100000 in
theorem touch_side : passing.tripOkH hitHints (some (0xB15D, [box 0xB15D 0xF7 (doneC [0, 1])])) 11 none feetM (cuts2 (hitJs.drop 11)) [box 0xDD5E 0xF5 touchC] [] = true := by native_decide

end Smb.Level.Play.Shrink
