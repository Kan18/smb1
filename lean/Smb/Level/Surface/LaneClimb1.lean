import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: his collision behind a stomp, in `soonS` -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem soon_climbs1 : climbOk soonS [[]] [2, 3] = true := by native_decide

end Smb.Level.Surface.Lanes
