import Smb.Level.Surface.LaneKit

/-! # `LaneKit`: slot 1 on the floor, over each column, whatever slot 0 holds -/
namespace Smb.Level.Surface.Lanes
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000
theorem floors2 : floorsOk 1 (turnTl 1 []) mates1 = true := by native_decide

end Smb.Level.Surface.Lanes
