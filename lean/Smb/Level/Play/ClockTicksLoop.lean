import Smb.Level.Play.ClockTicks

/-! # The check of the frames `looping` (see `ClockTicks`) -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem loop_frame : passing.frameOk tickHints looping phaseWatch (cutsOf loopJoints) = true := by native_decide

end Smb.Level.Play
