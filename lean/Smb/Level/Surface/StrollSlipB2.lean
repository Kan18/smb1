import Smb.Level.Surface.StrollSlip

/-! # How far he slides in one frame, from each height, with `broad[2]!` (see `StrollSlip`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem fall_table2 : slipOk (fallCases broad[2]!) = true := by native_decide

end Smb.Level.Surface.Home
