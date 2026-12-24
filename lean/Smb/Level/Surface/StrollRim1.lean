import Smb.Level.Surface.StrollRim

/-! # Sliding down the pole, the table `slipCases (0, [0x9E, 0x9F])` for `rimScreen` (see `StrollRim`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem rim_table1 : slipOk (slipCases (0, [0x9E, 0x9F]) rimScreen) = true := by native_decide

end Smb.Level.Surface.Home
