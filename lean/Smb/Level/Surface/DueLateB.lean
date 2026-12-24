import Smb.Level.Surface.DueLoader

/-! # The loader's cases for columns 215 to 227, behind the end of the object list -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem lateB : ((List.range 13).all fun c => (List.range 8).all fun t => lateOk (202 + (13 + c)) t) = true := by native_decide

end Smb.Level.Surface.Due
