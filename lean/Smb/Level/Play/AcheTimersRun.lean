import Smb.Level.Play.AcheTimersKit

/-! # From the pause test to the enemies' turn, for `$79E` and `$791` (see `AcheTimersKit`) -/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Sum Shrink

set_option maxRecDepth 100000 in
theorem own_ok : passing.tripOk movedHints (some (0xAEF6, [box 0xAEF6 0xF9 []])) none idleT (cuts2 ownJs) [gateBox acheSt] [] = true := by native_decide

end Smb.Level.Play.Idle
