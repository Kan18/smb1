import Smb.Level.Surface.GrabKit

/-! # The check of the second half for someone on the pole -/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem tail_grip : tailTOk gripT = true := by native_decide

end Smb.Level.Surface.Grab
