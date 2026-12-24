import Smb.Level.Play.ShrinkCuts

/-! # The check of the enemies' turn while he is interrupted (see `ShrinkCuts`), from `$AEF6` to `$AF10`: they leave all of `still` alone -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle

set_option maxRecDepth 100000 in
theorem foes_ok : passing.tripOk sizeHints (some (0xAF10, [box 0xAF10 0xF9 []])) none stillM [] [box 0xAEF6 0xF9 (sleepC [Idle.early])] [] = true := by native_decide

end Smb.Level.Play.Shrink
