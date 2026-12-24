import Smb.Level.Surface.AirKit

/-! # Checks for `OpenAir` -/
namespace Smb.Level.Surface.Steer
set_option maxRecDepth 100000
theorem open_right : openOk (rightAt (span 0 0x53)) openBands = true := by native_decide
theorem open_left : openOk (leftAt (span 0xE0 0x13)) openBands = true := by native_decide
theorem open_pole : (polePixels.all fun x => openOk (poleAt x) poleBands) = true := by native_decide
end Smb.Level.Surface.Steer
