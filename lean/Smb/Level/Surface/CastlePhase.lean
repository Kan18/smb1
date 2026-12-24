import Smb.Level.Surface.CastleGrip
import Smb.Level.Play.ClockPhase
import Smb.Level.Play.ClockHintsData

/-! # The timers' loop and `$77F`, at the end of the level -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

theorem last_phase : last.casesOk (clockHints ++ "\ntrack 77f\n") 0x8100 0x8119 0xFC clockRanges phaseCases = true := by native_decide

end Smb.Level.Surface.Home
