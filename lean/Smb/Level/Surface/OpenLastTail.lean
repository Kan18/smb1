import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.MapHints

/-! # `openLast`: the check of the second half of a frame -/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem last_tail : openLast.tripOk tailOf none none Easy.loose (cuts2 lastEasy.rest) Easy.middle [] = true := by native_decide

end Smb.Level.Surface.Open
