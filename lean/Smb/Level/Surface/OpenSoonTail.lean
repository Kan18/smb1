import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.MapHints

/-! # `openSoon`: the check of the second half of a frame -/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem soon_tail : openSoon.tripOk tailOf none none Easy.loose (cuts2 soonEasy.rest) Easy.middle [] = true := by native_decide

end Smb.Level.Surface.Open
