import Smb.Level.Play.IdleCuts

/-! # The check of a frame in which he dies (see `IdleCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem dying_frame : passing.frameOk goingHints dyingSt resting (cutsOf dyingJs) = true := by native_decide

end Smb.Level.Play.Idle
