import Smb.Level.Play.ClockPhase
import Smb.Level.Play.ClockModes

/-!
# When a frame of play moves `$77F`: the cuts

There are two ways past the timers' loop `$8100`: the pause, and `$747` at 2 or more. Both leave `$77F` alone, and the frame counter
`$09` tells them apart: the pause leaves it too. So `$09` is followed with `$77F`. Two checks: with `$747` below 2, `$09` changes only at the
cut that also moves `$77F` (`loopJoint`, checked in `ClockTicksLoop`); with any `$747` it changes only at `$8119` (`ClockTicksAny`).
The other cuts are those of `runJoints`. What the checks say is in `ClockPhased`.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem phase_table : passing.casesOk (clockHints ++ "\ntrack 77f\n") 0x8100 0x8119 0xFC clockRanges phaseCases = true := by native_decide
theorem passing_tocks : passing.puts tockCells = true := by native_decide

/-- The timers go down and the frame counter up: `$8100` to `$811B`. -/
def loopJoint : Joint passing := (phaseJointIn passing phase_table).seq (incJoint passing passing_limits passing_tocks) fun _ => trivial

def phaseWatch : Follow := { held := [0x77F, 0x09] }
def looping : Cells := (0x747, .set [0, 1]) :: runStart

def restJoints : List (Joint passing × Follow) :=
  [(markJointAt passing passing_limits 0x811B, phaseWatch),
   (forkJoint passing passing_limits 0xB764 clockAlts clock_cover, phaseWatch),
   (forkJoint passing passing_limits 0xB769 digitAlts (fun r m => digit_cover r (passing_mem.1 m)), phaseWatch), (upJoint.rooted 0xF7, phaseWatch),
   (runJoint.rooted 0xF7, phaseWatch),
   (markJointAt passing passing_limits 0xAF38, phaseWatch)]

def loopJoints : List (Joint passing × Follow) := (loopJoint, phaseWatch) :: restJoints
def anyJoints : List (Joint passing × Follow) :=
  (phaseJointIn passing phase_table, phaseWatch) :: (incJoint passing passing_limits passing_tocks, phaseWatch) :: restJoints

def tickHints : String := clockHints ++ "\ntrack 77f\ntrack 747\n"

theorem loop_start : passing.startOk (watched looping phaseWatch) = true := by native_decide
theorem any_start : passing.startOk (watched runStart phaseWatch) = true := by native_decide

theorem rest_free : ∀ j ∈ restJoints, ∀ r, j.1.need r := by
  intro j hj r
  simp only [restJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
theorem loop_needs (r : Ram) : Needs phaseWatch loopJoints r :=
  Needs.trivial (fun j hj r => (List.mem_cons.1 hj).elim (fun e => by subst e; trivial) fun h => rest_free j h r) r
theorem any_needs (r : Ram) : Needs phaseWatch anyJoints r :=
  Needs.trivial (fun j hj r => (List.mem_cons.1 hj).elim (fun e => by subst e; trivial) fun h =>
    (List.mem_cons.1 h).elim (fun e => by subst e; trivial) fun h => rest_free j h r) r

end Smb.Level.Play
