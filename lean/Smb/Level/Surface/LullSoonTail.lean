import Smb.Level.Surface.LullKit

/-! # `lullSoon`: from the enemies to the end of the frame -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem soon_tail : lullSoon.tripOk (tailHints ++ Map.markHints ++ Open.foeHints) none none (foes [] []) (cuts2 soonLull.tail) Play.lastLull [] = true := by native_decide

end Smb.Level.Surface.Rest
