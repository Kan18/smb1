import Smb.Level.Surface.FreshKit

/-! # Checks for `FreshOpen` -/
namespace Smb.Level.Surface.Steer
set_option maxRecDepth 100000
theorem gap_edge : (edgePixels.all fun x => gapOk (gapLeftAt x) gapBands) = true := by native_decide
end Smb.Level.Surface.Steer
