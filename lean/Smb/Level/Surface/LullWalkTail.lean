import Smb.Level.Surface.LullKit

/-! # `lullWalk`: from the enemies to the end of the frame -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem walk_tail : lullWalk.tripOk (tailHints ++ Map.markHints) none none (foes [] []) (cuts2 walkLull.tail) Play.lastLull [] = true := by native_decide

end Smb.Level.Surface.Rest
