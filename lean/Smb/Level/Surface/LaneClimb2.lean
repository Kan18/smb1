import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: his collision behind a stomp, in `soonS` -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem soon_climbs2 : climbOk soonS [[]] [4, 5] = true := by native_decide

end Smb.Level.Surface.Lanes
