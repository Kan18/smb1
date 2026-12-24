import Smb.Level.Pipe.WideArea

/-! # The first 31 frames of play, from any first control: the way to the pause test -/
namespace Smb.Level.Pipe.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride
set_option maxRecDepth 100000 in
theorem launch_gate : launchA.gateOk launchHints (0x09 :: launch0.cells ++ normalStart.map (·.1)) = true := by native_decide

end Smb.Level.Pipe.Wide
