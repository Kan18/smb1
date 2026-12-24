import Smb.Level.Surface.StrollPole

/-! # The first half of a frame on the pole with `$0E` = 5, at any height (see `StrollPole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem pole5_start : last.startOk poleWatch5 = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole5_gate : last.gateOk frameHints poleWatch5 = true := by native_decide
theorem pole5_within : ((poleHead5.cells ++ stClear.map (·.1)).all poleWatch5.contains) = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole5_head : last.tripOk poleHeadHints5 (some (0xAEF6, lastClear)) none poleHead5 headCuts5 [gateBox stClear] [] = true := by native_decide

end Smb.Level.Surface.Home
