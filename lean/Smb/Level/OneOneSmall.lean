import Smb.Level.OneOneFirst
import Smb.Level.Surface.Sized
import Smb.Level.Pipe.PipePhase
import Smb.Level.Room.BroughtSmall

/-!
# The legs for small Mario, as `Sized` asks for them
-/
namespace Smb.Level
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Surface
open Smb.Bound.Sweep (boot_seed)

/-- **From boot**: small Mario goes into the bonus pipe, or he is stopped, or 1261 frames of play are over. -/
theorem first_leg : FirstLeg := fun T => (to_pipe T).mono (fun q c h => by obtain ⟨rfl, h⟩ := h; exact boot_seed h) fun q c _ h => by
  rcases h with ⟨h1, h2, h3, _, h5, k, h6, h7⟩ | ⟨_, k, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨h1, h2, h3, ⟨h5.1, h5.2.2⟩, h5.2.1, k, h6, h7⟩
  · by_cases f : Fell k c
    · exact .inr (.inr ⟨k, h1, h2, h3, .inr f⟩)
    have s := h4.resolve_right f
    by_cases e : k = 1261
    · subst e; exact .inr (.inr ⟨1261, h1, h2, h3, .inl ⟨rfl, s.2, s.1⟩⟩)
    refine .inr (.inl ⟨k, h1, by omega, h3, s.1, s.2, ?_⟩)
    by_cases l : k ≤ 367
    · have := (h5 l).resolve_right fun g => s.1 (.inl g.engine)
      exact .inl ⟨by omega, this.2⟩
    · exact .inr ⟨by omega, h6.resolve_left f⟩
  · exact .inr (.inr ⟨1261, h1, Nat.le_refl _, h4, .inl ⟨rfl, h2, h3⟩⟩)

/-- Down the pipe and into the room he stays as he is. -/
theorem down_leg : DownLeg := Room.down_small

#print axioms first_leg
#print axioms down_leg
end Smb.Level
