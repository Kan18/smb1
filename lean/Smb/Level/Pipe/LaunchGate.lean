import Smb.Level.Pipe.LaunchArea

/-! # The first 31 frames of play: the way to the pause test (a check of its own, as it takes the longest) -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem launch_gate : launchA.gateOk launchHints (launch0.cells ++ normalStart.map (·.1)) = true := by native_decide

end Smb.Level.Pipe
