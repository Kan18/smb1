import Smb.Level.Room.SideChecks

/-!
# The way into the side pipe: the check of a frame's second half, the enemies
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem aside_tail : aside.tripOk (frameHints ++ coinHints) none none walking [] lastGoing [] = true := by native_decide

end Smb.Level.Room
