import Smb.Level.Play.ClockModes

/-! # The check of the frames `running` (see `ClockModes`) -/
namespace Smb.Level.Play
open Smb.Sum

set_option maxRecDepth 100000 in
theorem run_frame : passing.frameOk clockHints runStart running (cutsOf runJoints) = true := by native_decide

end Smb.Level.Play
