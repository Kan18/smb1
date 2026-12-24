import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: his collision behind a stomp, in `lastS` -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem last_climbs2b : climbOk lastS (third 2) [4, 5, 6] = true := by native_decide

end Smb.Level.Surface.Lanes
