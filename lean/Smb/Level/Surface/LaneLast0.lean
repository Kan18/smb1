import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: his collision in `lastS` -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem last_tags0 : tagsOk lastS (third 0) (List.range 11) = true := by native_decide

end Smb.Level.Surface.Lanes
