import Smb.Level.Surface.StrollClear

/-! # The first half of a frame on the clear way to the castle, and the collision's table (see `StrollClear`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

theorem air_table : last.casesOk feetHints 0xB15A 0xB15D 0xF5 stayRanges airCases = true := by native_decide
theorem ground_table : last.casesOk feetHints 0xB15A 0xB15D 0xF5 footRanges groundCases = true := by native_decide
set_option maxRecDepth 100000 in
theorem clear_start : last.startOk clearWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem clear_gate : last.gateOk frameHints clearWatch = true := by native_decide
theorem clear_within : ((clearHead.cells ++ stClear.map (·.1)).all clearWatch.contains) = true := by native_decide
set_option maxRecDepth 100000 in
theorem clear_head : last.tripOk clearHeadHints (some (0xAEF6, lastClear)) none clearHead headCutsC [gateBox stClear] [] = true := by native_decide

end Smb.Level.Surface.Home
