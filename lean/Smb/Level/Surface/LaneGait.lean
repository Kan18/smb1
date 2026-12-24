import Smb.Level.Surface.LaneStep

/-! # `LaneStep`: his speed and his box in his routine -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem soon_gaits : gaitsOk soonS = true := by native_decide
theorem last_gaits : gaitsOk lastS = true := by native_decide
theorem soon_spots : spotsOk soonS = true := by native_decide
theorem last_spots : spotsOk lastS = true := by native_decide

end Smb.Level.Surface.Lanes
