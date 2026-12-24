import Smb.Level.Surface.FreshKit

/-! # Checks for `FreshOpen` -/
namespace Smb.Level.Surface.Steer
set_option maxRecDepth 100000
theorem gap_left : gapOk (gapLeftAt (span 0xE0 0x13)) gapBands = true := by native_decide
end Smb.Level.Surface.Steer
