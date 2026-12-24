import Smb.Level.Surface.StrollSlip

/-! # Sliding down the pole, the table for the heights just above the block, where nothing is held for him, and `broad[0]!` (see `StrollSlip`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem slip_table10 : slipOk (slipCases (0, [0x9E, 0x9F]) broad[0]!) = true := by native_decide

end Smb.Level.Surface.Home
