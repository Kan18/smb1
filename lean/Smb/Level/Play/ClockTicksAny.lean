import Smb.Level.Play.ClockTicks

/-! # The check of the frames with any `$747` (see `ClockTicks`) -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem any_frame : passing.frameOk tickHints runStart phaseWatch (cutsOf anyJoints) = true := by native_decide

end Smb.Level.Play
