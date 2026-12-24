import Smb.Level.Surface.StrollStairs

/-! # The first half of a frame from the pole into the stairs (see `StrollStairs`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem back_start : last.startOk backWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem back_gate : last.gateOk frameHints backWatch = true := by native_decide
theorem back_within : ((backHead.cells ++ stBack.map (·.1)).all backWatch.contains) = true := by native_decide
set_option maxRecDepth 100000 in
theorem back_head : last.tripOk backHeadHints (some (0xAEF6, lastBack)) none backHead headCutsBack [gateBox stBack] [] = true := by native_decide

end Smb.Level.Surface.Home
