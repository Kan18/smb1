import Smb.Level.Play.EndingPhaseCuts
import Smb.Level.Play.EndingTail

/-!
# A frame of the ending is paused, or it moves `$77F`: the cuts while the timer is turned into points

With `$746` = 2 the star flag's turn takes one off the timer, or finds it empty and counts `$746` up. The check is made once for each slot `k` that the flag
may have: the other slots hold nothing that gets to the timer. Without a flag (a power-up has its slot) no slot does. The checks are in `EndingPhasePay0` to
`EndingPhasePay5` and `EndingPhasePayGone`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

/-- The star flag is in slot `k`, and the castle is read. -/
def starred (k : Slot) : Cells := others k ++ castle ++ [(idOf k, .set [0x31]), (onOf k, .set [1])]
def paysSt (k : Slot) : Cells := endSt [2] ++ starred k
/-- The cuts behind the timers: those of `points_frame0` to `points_frame5`. -/
def paysCuts (k : Slot) : List (Joint passing) :=
  EndKind.lead k .points ++ EndKind.task k .points ++ turnsOf k.val 6 ++ EndKind.taken k .points ++ [lateJoint]
def paysRest (k : Slot) : List (Joint passing × Follow) := (paysCuts k).map (·, endWatch)
def paysJoints (k : Slot) : List (Joint passing × Follow) :=
  (sortJoint, resting) :: (pauseJoint passing passing_limits, resting) :: (loopJoint, endWatch) :: paysRest k

/-- No slot holds the flag. -/
def goneSt : Cells := endSt [2] ++ (allTame ++ castle)

theorem pays_start : (allSlots.all fun k => passing.startOk (watched (paysSt k) resting)) = true := by native_decide
theorem gone_start : passing.startOk (watched goneSt resting) = true := by native_decide

end Smb.Level.Play
