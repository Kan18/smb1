import Smb.Level.Play.ClockArea

/-! # The checks of the calls that take one off the game timer, for `clock` and `passing` -/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem clock_award : clock.digitsOk callHints 0xD327 0xD331 0xF7 = true := by native_decide
theorem passing_run : passing.digitsOk callHints 0xB78B 0xB795 0xF7 = true := by native_decide

end Smb.Level.Play
