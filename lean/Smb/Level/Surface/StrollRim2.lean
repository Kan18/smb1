import Smb.Level.Surface.StrollRim

/-! # Sliding down the pole, the table `slipCases (0, [0xA0, 0xA1])` for `rimScreen` (see `StrollRim`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem rim_table2 : slipOk (slipCases (0, [0xA0, 0xA1]) rimScreen) = true := by native_decide

end Smb.Level.Surface.Home
