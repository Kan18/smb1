import Smb.Level.Play.ClockTicks
import Smb.Level.Play.EndingModes
import Smb.Level.Play.Stages

/-!
# A frame of the ending is paused, or it moves `$77F`: the cuts

The frames of `passing` that start with `$747` at 0. Up to the timers' loop (`loopJoint`) the cells `ruhe` are followed, those that the ending's
bounds are about, and that part can reach no other cut (`solo`). So a frame that goes around the loop is paused, and leaves them all alone.
A paused frame passes `$811B`, so there is no mark there. Behind the loop `$77F`, `$09` and `$747` are followed, and `$0E` once Mario has arrived. The checks are in `EndingPhaseWalk`, `EndingPhaseHalt` and `EndingPhaseEnd`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- What a paused frame leaves alone. -/
def ruhe : List UInt16 := [0x77F, 0x09, 0x747, 0x0E, 0x746, 0x787] ++ digitCells ++ stageCells ++ slotCells ++ allSlots.map waitOf
def resting : Follow := { held := ruhe, solo := true }
def endWatch : Follow := { held := [0x77F, 0x09, 0x747], loose := [ends] }

/-- He is on his way, or he has arrived; `$746` is one of `S`. -/
def goingSt : Cells := [(0x0E, walks.2), (0x746, .set [0]), (0x747, .set [0]), (0x7F8, .set [1, 2, 3, 4, 5, 6, 7, 8, 9])]
def endSt (S : List UInt8) : Cells := [(0x0E, ends.2), (0x30, .set (bytesFrom 0 48)), (0x31, .set (bytesFrom 0 48)), (0x32, .set (bytesFrom 0 48)), (0x746, .set S), (0x747, .set [0])]

def phaseHints : String := "track 77f\ntrack 747\ntrack e\ntrack 746\ntrack 776\nsplitcr 776 80f0 8178\n"
def goingHints : String := tickHints ++ phaseHints ++ "\ninline d67a\ntrack 756\ntrack 1f4\ntrack 1f6\nsplitcr 1f4 d948 d957\nsplitcr 1f6 d948 d957\n"
def arrivedHints : String := endHints ++ phaseHints

/-- While he is on his way only `SetPRout` sets `$747`, to `$FF`, and `$0E` with it. -/
def hits : List UInt8 := [9, 0xA, 0xB, 0xC]
theorem passing_hits : passing.puts (hitCells hits) = true := by native_decide
def hitHere : Joint passing := hitJoint passing passing_limits hits passing_hits
def goWatch : Follow := { held := [0x77F, 0x09, 0x747] }
def hitWatch : Follow := { held := [0x77F, 0x09, 0x747, 0x0E] }

/-- Behind the first cut at `SetPRout`. The time is up between `$B769` and `$B7A0`, and he dies there. -/
def hitRest : List (Joint passing × Follow) :=
  [(forkJoint passing passing_limits 0xB764 clockAlts clock_cover, hitWatch),
   (forkJoint passing passing_limits 0xB769 digitAlts (fun r m => digit_cover r (passing_mem.1 m)), hitWatch), (hitHere, hitWatch), (upJoint.rooted 0xF7, hitWatch),
   (runJoint.rooted 0xF7, hitWatch), (markJointAt passing passing_limits 0xAF38, hitWatch)]
def goingJoints : List (Joint passing × Follow) :=
  (sortJoint, resting) :: (pauseJoint passing passing_limits, resting) :: (loopJoint, goWatch) :: (hitHere, hitWatch) :: hitRest

/-- He grows, is hurt or dies, and `$747` has just been set. -/
def haltedSt : Cells := [(0x0E, .set hits), (0x746, .set [0]), (0x747, .set [0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF]),
  (0x7F8, .set [1, 2, 3, 4, 5, 6, 7, 8, 9])]
def haltWatch : Follow := { held := [0x0E, 0x747] }
def ticking : Joint passing := tickJoint passing passing_limits passing_tocks
def haltedJoints : List (Joint passing × Follow) :=
  [(sortJoint, resting), (pauseJoint passing passing_limits, resting), (ticking, haltWatch)] ++ (hitRest.map fun j => (j.1, haltWatch))
theorem halted_start : passing.startOk (watched haltedSt resting) = true := by native_decide

def arrivedJoints : List (Joint passing × Follow) :=
  [(sortJoint, resting), (pauseJoint passing passing_limits, resting), (loopJoint, endWatch)]

theorem going_start : passing.startOk (watched goingSt resting) = true := by native_decide
theorem arrived_start : passing.startOk (watched (endSt [0, 1, 3, 4]) resting) = true := by native_decide

end Smb.Level.Play
