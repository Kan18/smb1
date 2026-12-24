import Smb.Level.Surface.UnitSteerChecks

/-! # His routine up to `$B152`, in `late` -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem box_stretch : late.stretchOk frameHints 0xB0E9 0xB152 0xF7 [(0x0E, .set [8])] moveRanges = true := by native_decide

end Smb.Level.Surface.Steer
