import Smb.Level.Surface.HurtCuts

/-! # The injury's long checks in `last`: he blinks, `$79E` from `$80` on -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem tail_high : last.tripOk tailH none none powerM (cuts2 lastHurts.calmJs) [blinkAt true] [] = true := by native_decide

end Smb.Level.Surface.Hurts
