import Smb.Level.Surface.LaneCross

/-! # `LaneCross`: his collision in `soonS` -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem soon_tags2 : tagsOk soonS [[]] [0, 1, 4, 5, 6, 7, 8, 9, 10] = true := by native_decide

end Smb.Level.Surface.Lanes
