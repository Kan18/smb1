import Smb.Level.Play.IdleCuts

/-! # The check of a frame in which he grows or takes a flower, with any `$747` (see `IdleCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem grow_frame : passing.frameOk goingHints growSt resting (cutsOf growJs) = true := by native_decide

end Smb.Level.Play.Idle
