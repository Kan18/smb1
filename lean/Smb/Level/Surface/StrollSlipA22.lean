import Smb.Level.Surface.StrollSlip

/-! # Sliding down the pole, the table for the heights on it, where nothing is held for him, and `broad[2]!` (see `StrollSlip`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slip_table22 : slipOk (slipCases (0, [0xA0, 0xA1]) broad[2]!) = true := by native_decide

end Smb.Level.Surface.Home
