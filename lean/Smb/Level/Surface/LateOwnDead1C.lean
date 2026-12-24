import Smb.Level.Surface.LateOwnDead1A

/-! # As `LateOwnDead0`, for slot 1, with slot 0 in one of its classes -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem ctrl_dead1_2 : Cls.all.all (deadOk1 2) = true := by native_decide

end Smb.Level.Surface
