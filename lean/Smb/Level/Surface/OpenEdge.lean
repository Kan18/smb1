import Smb.Level.Surface.AirKit

/-! # Checks for `OpenAir` -/
namespace Smb.Level.Surface.Steer
set_option maxRecDepth 100000
theorem open_edge : (edgePixels.all fun x => openOk (leftAt x) openBands) = true := by native_decide
end Smb.Level.Surface.Steer
