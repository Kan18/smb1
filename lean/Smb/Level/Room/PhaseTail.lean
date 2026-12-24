import Smb.Level.Room.PhaseHead
import Smb.Level.Room.DescentTail

/-! # `$77F` on the way down the bonus pipe: the check of a frame's second half -/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

theorem timing_tail : descent.tripOk (frameHints ++ coinHints) none none timing (cuts2 timingTail) lastGoing [] = true := by native_decide

end Smb.Level.Room
