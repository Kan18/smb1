import Smb.Level.Play.StandCuts

/-! # The check of a frame in which he is hurt, `$747` at `$F2` or more (see `StandCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem stand_hurt : passing.frameOk goingHints hurtS restC (cutsOf (standJs standM)) = true := by native_decide

end Smb.Level.Play.Idle
