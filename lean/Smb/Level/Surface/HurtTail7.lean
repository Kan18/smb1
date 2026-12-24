import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 3 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem free3 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 3])) none freeL (cuts2 (lastHurts.turnJs 3)) [freeB 3] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce3 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 3])) none (bounceL 3) (cuts2 lastHurts.againJs) [bounceB 3] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone3 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 3])) none restM [] [goneB 0xAF05 3] [] = true := by native_decide

end Smb.Level.Surface.Hurts
