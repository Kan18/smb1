import Smb.Level.Play.ShrinkCuts
import Smb.Level.Play.IdleHints

/-!
# While he is hurt `$79E` and `$791` stand still: the pieces

`$0E` = `$A` and `$747` at `$CA` or more: `DecTimers` is not run, no enemy looks for him, and a hammer needs `$747` = 0. So in one frame `$79E`, which is 8 from the hit on, stays, and so does the stomps' count `$791`.

The frame is cut at the enemies' turn (`$AEF6`) and behind it (`$AF10`). A check of the frame in one piece fails: it loses `$0E` in his routine, and takes 8 for possible at the enemies. Here `$0E` may be set in his routine to
2 to 6 only (`$747` as it is), and the enemies' check starts from that.
-/
namespace Smb.Level.Play.Idle
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum
open Shrink (box idleM restJs)

def twoT : List UInt16 := [0x79E, 0x791]
/-- Up to the count. -/
def idleT : Follow := { held := twoT ++ idleM.held }
/-- In his routine. -/
def ownT : Follow := { held := twoT ++ [0x747, 0x746, 0x7F8], loose := [(0x0E, .set [2, 3, 4, 5, 6])] }
/-- The enemies. -/
def foesT : Follow := { held := twoT ++ [0x0E, 0x747, 0x746, 0x7F8] }
def acheT : Follow := { held := twoT }

def acheSt : Cells := [early, (0x0E, .set [0xA]), (0x747, bytes (within 0xCA 0xFF)), hundreds]
/-- At the enemies, and behind them. -/
def tailSt : Cells := [early, (0x0E, .set [2, 3, 4, 5, 6, 0xA]), (0x747, bytes (within 0xC9 0xFE)), hundreds]
def ownJs : List (Station passing) := [(.must, pauseJoint passing passing_limits, idleT), (.gate, ticking, ownT)]

theorem idle_start : passing.startOk idleT.held = true := by native_decide
theorem idle_gate : passing.tripOk goingHints (some (0x80F0, [gateBox []])) none idleT [] [startBox []] [] = true := by native_decide

end Smb.Level.Play.Idle
