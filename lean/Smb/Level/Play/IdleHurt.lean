import Smb.Level.Play.IdleCuts
import Smb.Level.Play.IdleHints

/-! # The check of a frame in which he is hurt, with any `$747` (see `IdleCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem hurt_frame : passing.frameOk movedHints hurtSt resting (cutsOf hurtJs) = true := by native_decide

end Smb.Level.Play.Idle
