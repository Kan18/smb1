import Smb.Level.Room.WideArea

/-! # The checks of the timers' loop, of `$787`, of the digits, of his routine and of the push, for `roomWide` -/
namespace Smb.Level.Room
open Smb.Sum Smb.Level.Play

theorem wide_timers : roomWide.casesOk frameHints 0x8100 0x8119 0xFC clockRanges timerCases = true := by native_decide
theorem wide_reset : roomWide.casesOk frameHints 0xB786 0xB78B 0xF7 [(0x787, 0x787)] resetCases = true := by native_decide
theorem wide_less : roomWide.digitsOk callHints 0xB78B 0xB795 0xF7 = true := by native_decide
theorem wide_move : roomWide.moveOk frameHints = true := by native_decide
theorem wide_push : roomWide.pushOk = true := by native_decide

end Smb.Level.Room
