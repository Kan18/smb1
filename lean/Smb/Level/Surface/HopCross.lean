import Smb.Level.Play.HopFrame
import Smb.Level.Surface.FlatRise

/-!
# The frames of the pole's side as `Went`

`rise_tick` follows his height (`$CE`, `$416`, `$9F`, `$433`) through a frame, with the states `s` where his routine begins, `q` behind his movement and `e` at the enemies.
The generic cuts of `Area.Checks.went` say nothing of `$CE`. `went_across`: those states make a `Went`, so `HopStep` can be shown in the run that knows his height.

Not used yet. Missing for the exit pipe's top (`$CE` = `$90`): a table like `flights` of `Play.LaunchUp` for a jump from `$90` (counted once, not proved: 15 runs behind
a jump, for each `$700`, he is still above `$90`), no ceiling over the pipe, and where his feet leave it.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Collided Aside)

/-- **From the start of a frame to the enemies**, if he is still in normal control there. -/
theorem went_across {r s q e : Ram} (h : Same r s) (dry : Fall.Dry r) (m : Moved s q) (k : Collided q e) (e8 : e 0x0E = 8) : ∃ y z, Play.Went r s q y z e := by
  have st : Play.Stepped s q := ⟨m.same, h.dry dry, fun _ => m.agree⟩
  have en : ∀ i ∈ enters, s i = r i := fun i hi => h i (by revert i; native_decide)
  have go : ∀ i ∈ strides, i ∈ Falling.going := by decide
  have kept {a b : Ram} (c : Falling.Still a b) : Kept a b := ⟨fun i hi => c i (go i (List.mem_cons_of_mem _ hi)), .inl (c _ (by decide))⟩
  rcases (Collided.beside k e8).2 with c | ⟨a, b, c, p, d⟩
  · exact ⟨q, q, en, st, fun _ _ => rfl, .inl rfl, kept c⟩
  · exact ⟨a, b, en, st, fun i hi => c i (go i hi), .inr p, kept d⟩

#print axioms went_across
end Smb.Level.Surface.Steer
