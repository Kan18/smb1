import Smb.Level.Room.CalmArea

/-!
# The check of the first half of a frame in `calm`

From `$808F` to the pause test (`calm_start`, `calm_gate`), and from there to the enemies at `$AEF6` (`calm_head`): a paused frame ends there and
leaves everything in `followedHead` alone; else the timers go down at the cut `$8100` and his routine is the cut `walkCut`.
-/
namespace Smb.Level.Room
open Smb.Sum Smb.Level.Play

theorem calm_start : calm.startOk followedHead.held = true := by native_decide
set_option maxRecDepth 100000 in
theorem calm_gate : calm.gateOk frameHints followedHead.held = true := by native_decide
set_option maxRecDepth 100000 in
theorem calm_head : calm.tripOk calmHeadHints (some (0xAEF6, lastCalm)) none followedHead headCuts [gateBox calmState] [] = true := by native_decide

end Smb.Level.Room
