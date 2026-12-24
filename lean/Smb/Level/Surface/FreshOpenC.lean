import Smb.Level.Surface.FreshKit

/-! # Checks for `FreshOpen` -/
namespace Smb.Level.Surface.Steer
set_option maxRecDepth 100000
theorem gap_right : gapOk (gapRightAt (span 0 0x40)) gapBands = true := by native_decide
end Smb.Level.Surface.Steer
