import Smb.Level.Play.StandCuts

/-! # The check of a frame in which he takes a flower, `$747` one of `$C2` to `$C5` and `$F9` (see `StandCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem stand_flower : passing.frameOk goingHints flowerS restC (cutsOf (standJs standM)) = true := by native_decide

end Smb.Level.Play.Idle
