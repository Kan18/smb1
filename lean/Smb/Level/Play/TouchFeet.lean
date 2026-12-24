import Smb.Level.Play.ShrinkCuts

/-! # A hurt Mario's collision from the test of his feet (`$DCF6`) to `$B15D`, on any map: the last stations of `hit_ok`. A check for `TouchTail`. -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle Smb.Abs

/-- At the test of his feet or at his sides: which part of him is looked at (`$EB`), and where the collision's routine returns to. -/
def touchC : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xC9 0xEF)), (0x70B, .set [0, 1]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xEB, .set [0, 7, 0xE]), (0x1F6, .set [0x5C]), (0x1F7, .set [0xB1])] ++ homeC

set_option maxRecDepth 100000 in
theorem touch_feet : passing.tripOkH hitHints (some (0xB15D, [box 0xB15D 0xF7 (doneC [0, 1])])) 8 none feetM (cuts2 (hitJs.drop 8)) [box 0xDCF6 0xF5 touchC] [] = true := by native_decide

end Smb.Level.Play.Shrink
