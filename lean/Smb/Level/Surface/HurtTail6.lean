import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 2 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem free2 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 2])) none freeL (cuts2 (lastHurts.turnJs 2)) [freeB 2] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce2 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 2])) none (bounceL 2) (cuts2 lastHurts.againJs) [bounceB 2] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone2 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 2])) none restM [] [goneB 0xAF05 2] [] = true := by native_decide

end Smb.Level.Surface.Hurts
