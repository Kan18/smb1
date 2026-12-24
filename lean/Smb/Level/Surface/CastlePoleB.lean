import Smb.Level.Surface.CastlePole

/-! # The table of his routine on the pole, with the screen's left edge on page `$C`, and the timers' loop (see `CastlePole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play Smb.Level.Room

set_option maxRecDepth 100000 in
theorem pole_table1 : last.casesOk poleHints 0xB0E9 0xB15A 0xF7 poleRanges (poleCases screens[1]!) = true := by native_decide
set_option maxRecDepth 100000 in
theorem pole_table2 : last.casesOk poleHints 0xB0E9 0xB15A 0xF7 poleRanges (poleCases screens[2]!) = true := by native_decide

/-- The timers' loop lowers `$783` and `$789`, unless they are 0. -/
theorem pole_783 : last.casesOk (frameHints ++ "track 783\n") 0x8100 0x8119 0xFC clockRanges (lowerCases 0x783) = true := by native_decide
theorem pole_789 : last.casesOk (frameHints ++ "track 789\n") 0x8100 0x8119 0xFC clockRanges (lowerCases 0x789) = true := by native_decide

end Smb.Level.Surface.Home
