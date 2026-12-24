import Smb.Level.Surface.StrollRim

/-! # Sliding down the pole, the table `fallCases` for `rimScreen` (see `StrollRim`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem rim_table3 : slipOk (fallCases rimScreen) = true := by native_decide

end Smb.Level.Surface.Home
