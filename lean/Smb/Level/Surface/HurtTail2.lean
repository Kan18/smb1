import Smb.Level.Surface.HurtCuts

/-! # The injury's long checks in `last`: odd frames -/
namespace Smb.Level.Surface.Hurts
open Smb.Level Smb.Level.Play Smb.Level.Play.Hurt Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem tail_odd : last.tripOk tailH none none freeM (cuts2 lastHurts.tailJs) [oddAt] [] = true := by native_decide

end Smb.Level.Surface.Hurts
