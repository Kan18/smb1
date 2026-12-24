import Smb.Level.Surface.StrollSlip

/-! # The first half of a frame of the slide (see `StrollSlip`), with Down held for him (4) and with nothing held (0) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem slip_start : last.startOk slipWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem slip_gate : last.gateOk frameHints slipWatch = true := by native_decide
theorem slip_within : ([4, 0] : List UInt8).all (fun b => (slipHead.cells ++ (stSlip (pressed b)).map (·.1)).all slipWatch.contains) = true := by native_decide
set_option maxRecDepth 100000 in
theorem slip_head4 : last.tripOk slipHeadHints (some (0xAEF6, lastSlip)) none slipHead (headCutsSlip 4) [gateBox (stSlip (pressed 4))] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem slip_head0 : last.tripOk slipHeadHints (some (0xAEF6, lastSlip)) none slipHead (headCutsSlip 0) [gateBox (stSlip (pressed 0))] [] = true := by native_decide

end Smb.Level.Surface.Home
