import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 4 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem free4 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 4])) none freeL (cuts2 (lastHurts.turnJs 4)) [freeB 4] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce4 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 4])) none (bounceL 4) (cuts2 lastHurts.againJs) [bounceB 4] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone4 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 4])) none restM [] [goneB 0xAF05 4] [] = true := by native_decide

end Smb.Level.Surface.Hurts
