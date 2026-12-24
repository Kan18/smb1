import Smb.Level.Surface.HitPathCut

/-! # The misc objects, with `full` -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem wide_misc : softs.all miscW = true := by native_decide

end Smb.Level.Surface.Hits
