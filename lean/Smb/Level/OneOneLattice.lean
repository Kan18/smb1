import Smb.Level.OneOneSmall
import Smb.Level.Surface.Lattice
import Smb.Level.Room.WideRamp

/-!
# What the graph with the phase asks for, as far as it is proved
-/
namespace Smb.Level
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Surface
open Smb.Bound.Sweep (boot_seed)

/-- **From boot, with the phase**: 514 moves of `$77F` when small Mario goes into the bonus pipe. -/
theorem first_phased : Lattice.FirstPhased := fun T => (to_pipe T).mono (fun q c h => by obtain ⟨rfl, h⟩ := h; exact boot_seed h) fun q c _ h => by
  rcases h with ⟨h1, h2, h3, h4, h5, k, h6, h7⟩ | ⟨_, k, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inl ⟨⟨h1, h2, h3, ⟨h5.1, h5.2.2⟩, h5.2.1, k, h6, h7⟩, h4⟩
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

/-- The bonus room takes any Mario at least 85 frames. -/
theorem room_leg_85 : RoomLeg 85 := fun L T start hL =>
  (Room.room_leg_ramp L T start hL).mono (fun _ _ h => h) fun q c _ ⟨h1, h2, h3⟩ =>
    h3.imp (fun s => ⟨s.1, s.2, h1, h2⟩) fun s => ⟨by omega, fallout_of s.2⟩

theorem room_leg_82 : RoomLeg 82 := fun L T start hL =>
  (room_leg_85 L T start hL).mono (fun _ _ h => h) fun _ _ _ h => h.imp (fun h => ⟨by omega, h.2⟩) id

/-- 1796 frames, from small Mario's phase in the room and the phase in the ending. -/
theorem any_1796_of (Rs : Lattice.SmallPhased) (C : Lattice.Close 1763) : Plan.CpuCleanBound 1796 := Lattice.latticed_1796 first_phased Rs room_leg_82 C

#print axioms any_1796_of
end Smb.Level
