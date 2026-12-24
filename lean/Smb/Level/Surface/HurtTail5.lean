import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 1 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem free1 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 1])) none freeL (cuts2 (lastHurts.turnJs 1)) [freeB 1] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce1 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 1])) none (bounceL 1) (cuts2 lastHurts.againJs) [bounceB 1] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone1 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 1])) none restM [] [goneB 0xAF05 1] [] = true := by native_decide

end Smb.Level.Surface.Hurts
