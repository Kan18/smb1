import Smb.Level.Surface.StrollSlip

/-! # The second half of a frame of the slide (see `StrollSlip`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem slip_tail : last.tripOk slipTailHints none none slipTail tailCutsSlip lastSlip [] = true := by native_decide

end Smb.Level.Surface.Home
