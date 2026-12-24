import Smb.Level.Surface.OpenKit
import Smb.Level.Surface.MapHints

/-! # `openSoon`: the way to the pause test -/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem soon_gate : openSoon.gateOk nearHints poisedCells = true := by native_decide

end Smb.Level.Surface.Open
