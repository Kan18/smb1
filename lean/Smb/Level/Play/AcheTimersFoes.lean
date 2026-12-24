import Smb.Level.Play.AcheTimersKit

/-! # The enemies' turn, for `$79E` and `$791` (see `AcheTimersKit`) -/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Sum Shrink

set_option maxRecDepth 100000 in
theorem foesT_ok : passing.tripOk sizeHints (some (0xAF10, [box 0xAF10 0xF9 []])) none foesT [] [box 0xAEF6 0xF9 tailSt] [] = true := by native_decide

end Smb.Level.Play.Idle
