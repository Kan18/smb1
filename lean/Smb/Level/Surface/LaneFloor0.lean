import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: slot 0 on the floor, over each column -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem floors0 : floorsOk 0 (turnTl 0 []) mates0 = true := by native_decide

end Smb.Level.Surface.Lanes
