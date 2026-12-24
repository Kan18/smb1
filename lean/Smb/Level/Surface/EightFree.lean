import Smb.Level.Surface.EightLeg
import Smb.Level.Surface.IdleRoam

/-!
# `$747` = 0 behind the tick in which he takes the pole

`grab_free`: the premise `GrabFree` of `eight_leg`, from what a frame of a small Mario does to `$0E` and `$747` (`Roams.small`).
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

theorem grab_free : GrabFree := fun {_ _ _} near hq t on => by
  rcases near.roams.small (by decide) hq t near.calm.engine near.calm.small with ⟨_, z⟩ | ⟨e, _⟩
  · exact z
  · rcases e with e | e <;> rcases on with o | o <;> rw [e] at o <;> exact absurd o (by decide)

#print axioms grab_free
end Smb.Level.Surface.Wide
