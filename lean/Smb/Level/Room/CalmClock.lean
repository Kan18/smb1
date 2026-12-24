import Smb.Level.Room.CalmArea

/-! # The checks of the timers' loop, of `$787` and of the digits, for `calm` -/
namespace Smb.Level.Room
open Smb.Sum Smb.Level.Play

theorem calm_timers : calm.casesOk frameHints 0x8100 0x8119 0xFC clockRanges timerCases = true := by native_decide
theorem calm_reset : calm.casesOk frameHints 0xB786 0xB78B 0xF7 [(0x787, 0x787)] resetCases = true := by native_decide
theorem calm_less : calm.digitsOk callHints 0xB78B 0xB795 0xF7 = true := by native_decide

end Smb.Level.Room
