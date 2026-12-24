import Smb.Level.Surface.Route
import Smb.Level.Surface.Checked
import Smb.Level.Pipe.Checked

/-!
# The surface of 1-1 is not enough

**`no_surface_exit`**: a run from boot which stays clean and has not gone down the bonus pipe is safe and in World 1-1 before charge 1910.
So whoever leaves the level in fewer than 1943 frames has gone down the bonus pipe, at charge 531 or later. What follows the pipe is not
treated here.
-/
namespace Smb.Level.Surface
open Smb.Plan Smb.Hardware Smb.Level

/-- From boot to the bonus pipe, before charge 1910. -/
theorem to_the_pipe : Leg oneOne 1910 (fun q c => q = 0 ∧ Boot.Start c) fun q c => Bonus q c ∧ FromBoot oneOne q c :=
  surface_route Pipe.blank_checks Pipe.cap_checks walk_checks near_checks

/-- **Without the bonus pipe the level is not left before charge 1910.** -/
theorem no_surface_exit {c₀ c : Plan.Core} {q : Nat} (b : Boot.Start c₀) (path : Until oneOne Bonus 0 c₀ q c) (hq : q < 1910)
    (none : ¬ Bonus q c) : Safe oneOne c := by
  have lift : ∀ {q c}, Until oneOne Bonus 0 c₀ q c → Until oneOne (fun q c => Bonus q c ∧ FromBoot oneOne q c) 0 c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne e.1) t
  exact to_the_pipe 0 c₀ ⟨rfl, b⟩ q c (lift path) hq (.inr fun e => none e.1)

#print axioms to_the_pipe
#print axioms no_surface_exit
end Smb.Level.Surface
