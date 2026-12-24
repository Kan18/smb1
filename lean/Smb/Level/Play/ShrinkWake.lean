import Smb.Level.Play.ShrinkCuts

/-! # The check of the enemies' turn in the frame in which an interruption ends (see `ShrinkCuts`): he can be hit again, but `$70B` stays 0 -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem foes8_ok : passing.tripOk goingHints (some (0xAF10, [box 0xAF10 0xF9 []])) none onlyM [] [box 0xAEF6 0xF9 (Idle.early :: awakeC)] [] = true := by native_decide

end Smb.Level.Play.Shrink
