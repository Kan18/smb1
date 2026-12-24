import Smb.Level.Surface.StrollSlip

/-! # Sliding down the pole, the table for `slipHeights[0]!` and `broad[2]!` (see `StrollSlip`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slip_table02 : slipOk (slipCases slipHeights[0]! broad[2]!) = true := by native_decide

end Smb.Level.Surface.Home
