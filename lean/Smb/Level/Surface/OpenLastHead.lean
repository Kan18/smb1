import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.MapHints

/-! # `openLast`: the check of the first half of a frame -/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem last_head : openLast.tripOk headOf (some (0xAEF6, Easy.middle)) none poised (cuts2 lastEasy.head) [gateBox st8] [] = true := by native_decide

end Smb.Level.Surface.Open
