import Smb.Level.Play.IdleCuts

/-! # The check of a frame in which he grows or takes a flower, with `$747` at `$C9` or more (see `IdleCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem stay_frame : passing.frameOk goingHints staySt resting (cutsOf stayJs) = true := by native_decide

end Smb.Level.Play.Idle
