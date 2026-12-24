import Smb.Level.Play.AcheTimersKit

/-! # Behind the enemies' turn, for `$79E` and `$791` (see `AcheTimersKit`) -/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Sum Shrink

set_option maxRecDepth 100000 in
theorem tailT_ok : passing.tripOk sizeHints none none acheT (cuts2 (restJs acheT)) [box 0xAF10 0xF9 tailSt] [] = true := by native_decide

end Smb.Level.Play.Idle
