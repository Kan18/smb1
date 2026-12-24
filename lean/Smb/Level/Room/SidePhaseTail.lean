import Smb.Level.Room.SidePhaseHead

/-! # `$77F` on the way into the side pipe: the check of a frame's second half -/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem pacing_tail : aside.tripOk (frameHints ++ coinHints) none none pacing [] lastGoing [] = true := by native_decide

end Smb.Level.Room
