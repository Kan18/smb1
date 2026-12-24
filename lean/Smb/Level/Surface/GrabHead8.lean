import Smb.Level.Surface.GrabFore

/-! # The check of the first half of a frame in which he may take the pole: normal control -/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem head8 : headOk [8] = true := by native_decide

end Smb.Level.Surface.Grab
