import Smb.Level.Surface.HitMeet

/-!
# `HitMeet` for slot 1 with slot 0 live
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem meet1_live : meetAll (turnR [0, 1] ++ meetR ++ allR) 1 (liveC 0) = true := by native_decide

end Smb.Level.Surface.Hits
