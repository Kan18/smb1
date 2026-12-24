import Smb.Movement.LaunchCheck

/-! The launch model tests a walk-off using the position *before* a run.
The gameplay probe uses the position after the horizontal move. A run
starting at 19.5 pixels can pass 21 pixels before the floor check. -/
namespace Smb.Bound.ExitCrossing
open Smb.Movement

def exitPipeMode : Mode := { exitMode with walkAt := 21 * 256 - 640 }

/-- At most one 2.5-pixel movement step separates the two tests. -/
theorem walkoff_allowed_before {p q : Int} (hit : 21 * 256 ≤ q) (step : q ≤ p + 640) :
    exitPipeMode.walkAt ≤ p := by change 4736 ≤ p; omega

theorem exitPipe_check : verified exitPipeMode #[(exitStart,0)] 11024 34 = true := by
  native_decide

theorem exitPipe_launch_bound (l : List Frame) (hl : l.length = 34)
    (allowed : RunOk exitPipeMode l exitStart 0) : (run exitPipeMode l exitStart 0).2 ≤ 11024 :=
  verified_sound _ _ _ _ exitPipe_check l hl (exitStart,0) (by simp) allowed

#print axioms exitPipe_launch_bound
end Smb.Bound.ExitCrossing
