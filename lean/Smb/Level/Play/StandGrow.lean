import Smb.Level.Play.StandCuts

/-! # The check of a frame in which he grows or takes a flower, `$747` at `$C6` or more but not `$F9` (see `StandCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem stand_grow : passing.frameOk goingHints growS restC (cutsOf (standJs standM)) = true := by native_decide

end Smb.Level.Play.Idle
