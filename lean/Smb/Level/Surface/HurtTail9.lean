import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 5 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

/-- The collision is called from two places there; `$1F6` keeps them apart. -/
theorem free5 : last.tripOk (tailH ++ "splitcr 1f6 8000 ffff\n") (some (0xAF08, [endB 0xAF08 5])) none freeL (cuts2 (lastHurts.turnJs 5)) [freeB 5] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce5 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 5])) none (bounceL 5) (cuts2 lastHurts.againJs) [bounceB 5] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone5 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 5])) none restM [] [goneB 0xAF05 5] [] = true := by native_decide

end Smb.Level.Surface.Hurts
