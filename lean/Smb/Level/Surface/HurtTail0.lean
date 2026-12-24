import Smb.Level.Surface.HurtCuts

/-! # The injury's checks in `last`: an even frame, its beginning, the ways between the turns, and its end -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem legs_fire : ([[0, 1], [2]] : List (List UInt8)).all (fun v => last.tripOk tailHints (some (0xAF05, [endB 0xAF05 0])) none freeL [] [tailAt [] [(0x756, .set v)]] []) = true := by
  native_decide
set_option maxRecDepth 100000 in
theorem legs_next : ([0, 1, 2, 3, 4] : List Foe).all (fun j => last.tripOk tailH (some (0xAF05, [endB 0xAF05 (j + 1)])) none restM [] [endB 0xAF08 j] []) = true := by native_decide
set_option maxRecDepth 100000 in
theorem legs_over : last.tripOk tailH none none powerM (cuts2 lastHurts.lastJs) [overB] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem legs_lost : last.tripOk tailH none none lostL (cuts2 lastHurts.goneJs) [goneB 0xAF08 5] [] = true := by native_decide

end Smb.Level.Surface.Hurts
