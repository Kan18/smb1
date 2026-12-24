import Smb.Level.Play.ShrinkCuts

/-! # The check of a hurt Mario's collision with the blocks (see `ShrinkCuts`), from `$B15A` to `$B15D`, whether his size changes (`$70B` = 1) or not -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem hit_ok : passing.tripOkH hitHints (some (0xB15D, [box 0xB15D 0xF7 (doneC [0, 1])])) 0 none flyM (cuts2 hitJs) [box 0xB15A 0xF7 (hurtC [0, 1] ++ groundC ++ homeC)] [] = true := by native_decide

end Smb.Level.Play.Shrink
