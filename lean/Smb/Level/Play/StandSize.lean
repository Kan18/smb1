import Smb.Level.Play.StandCuts

/-! # The check of a frame in which his size changes (see `StandCuts`) -/
namespace Smb.Level.Play.Idle
open Smb.Sum

set_option maxRecDepth 100000 in
theorem stand_size : passing.frameOk sizeHints sizeS restC (cutsOf (standJs sizeM)) = true := by native_decide

end Smb.Level.Play.Idle
