import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, the turn of slot 0 -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem free0 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 0])) none freeL (cuts2 (lastHurts.turnJs 0)) [freeB 0] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem bounce0 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 0])) none (bounceL 0) (cuts2 lastHurts.againJs) [bounceB 0] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem gone0 : last.tripOk tailH (some (0xAF08, [endB 0xAF08 0])) none restM [] [goneB 0xAF05 0] [] = true := by native_decide

end Smb.Level.Surface.Hurts
