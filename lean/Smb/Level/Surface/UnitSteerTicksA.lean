import Smb.Level.Surface.LateStep
import Smb.Level.Room.CalmDown

/-! # The timers `$782`, `$783` and `$785` in the timers' loop (see `UnitSteerClock`) -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Room (lowerCases)

theorem tick_tablesA : [(0x782 : UInt16), 0x783, 0x785].all (fun a => late.casesOk (frameHints ++ "track " ++ hex a.toNat ++ "\n") 0x8100 0x8119 0xFC clockRanges (lowerCases a)) = true := by native_decide

end Smb.Level.Surface.Steer
