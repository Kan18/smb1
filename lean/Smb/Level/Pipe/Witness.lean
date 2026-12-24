import Smb.Level.Pipe.Spec
import Smb.Tas

/-!
# The recorded run reaches the pipe after 563 inputs

HappyLee's run, from power-on with `tasInputs`: the pipe event is not shown after 562 inputs and is
after 563, inside the no-overflow assumption and with no CPU-side guard tripped. The handler that
sets `$0E` = 3 is entered in frame 562, at charge 530 (frames 32 to 562 hold 530 entries and one
area clear, the level's load in frame 41). So `Earliest` (`Bound 563`) is the best
bound there is: `not_bound_564`.

Kept out of the imports of `Smb.Level.Pipe.Spec`, as `Plan.Check` is kept out of the plan.
-/
namespace Smb.Level.Pipe
open Smb Smb.Goal Smb.Plan Smb.Level

theorem tas_pipe :
    pipeSpec.outN (at' tasInputs 562) = false ∧ pipeSpec.outN (at' tasInputs 563) = true ∧
      NoOverflow (tasInputs.take 563) ∧ cpuFault (tasInputs.take 563) = false := by
  unfold NoOverflow
  native_decide

theorem tas_length : (tasInputs.take 563).length = 563 := by native_decide

/-- `Earliest` cannot be improved: the recorded run is a clean input of 563 frames that shows the
event. -/
theorem not_bound_564 : ¬ pipeSpec.Bound 564 := by
  intro h
  obtain ⟨-, h1, h2, -⟩ := tas_pipe
  have := (h (tasInputs.take 563) (by rw [tas_length]; decide) ((assumes_pipe _).2 h2)).1
  unfold at' at h1
  rw [this] at h1
  exact Bool.false_ne_true h1

#print axioms tas_pipe
#print axioms not_bound_564
end Smb.Level.Pipe
