import Smb.Level.Play.ClockArea

/-! # The smaller checks for `clock` and `passing`: the timers, `$787`, the level loader -/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem clock_timers : clock.casesOk clockHints 0x8100 0x8119 0xFC clockRanges timerCases = true := by native_decide
theorem passing_timers : passing.casesOk clockHints 0x8100 0x8119 0xFC clockRanges timerCases = true := clock_timers
theorem passing_reset : passing.casesOk clockHints 0xB786 0xB78B 0xF7 [(0x787, 0x787)] resetCases = true := by native_decide
theorem clock_loader : clock.routineOk loaderHints 0xAF92 0xF9 = true := by native_decide
theorem passing_loader : passing.routineOk loaderHints 0xAF92 0xF9 = true := clock_loader

end Smb.Level.Play
