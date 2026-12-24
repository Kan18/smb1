import Smb.Level.Surface.StrollRim

/-! # Sliding down the pole, the table `slipCases slipHeights[0]!` for `rimScreen` (see `StrollRim`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem rim_table0 : slipOk (slipCases slipHeights[0]! rimScreen) = true := by native_decide

end Smb.Level.Surface.Home
