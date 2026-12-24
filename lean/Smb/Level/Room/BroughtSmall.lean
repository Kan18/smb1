import Smb.Level.Room.BroughtPhase
import Smb.Level.Room.WalkStep

/-!
# Small Mario from the bonus pipe to control in the room

He is small in the room too, and it is still the first player's turn: `into_room_small` with the phase of `$77F`, `down_small` without it.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- **`into_room_phased` for small Mario.** -/
theorem into_room_small (L N E T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧
        c.p.ram 0x747 = 0 ∧ Phased N E q c.p.ram ∧ Small c.p.ram)
      fun q c => (start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ Play.left c.p.ram + q ∧
        Phased (N + 90) (E + 1) q c.p.ram) ∧ Small c.p.ram :=
  fun q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, h7, sm⟩ => ((into_room_turn 1 (c₀.p.ram 0x756) 0 True L N E T start).mono (fun _ _ h => h)
    fun _ _ _ ⟨⟨a, b, c, d, e, f⟩, z4, _, z3⟩ => ⟨⟨a, b, c, d, e, f trivial⟩, z4, z3⟩) q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, fun _ => h7, sm.size, rfl, sm.player⟩

/-- **The same without the phase**, and `$756` stays 0, as `DownLeg` in `Surface/Sized` asks for it. -/
theorem down_small (L T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Sinking c ∧ Decimal c.p.ram ∧ c.p.ram 0x787 ≤ 0x18 ∧ L ≤ Play.left c.p.ram + q ∧ c.p.ram 0x747 = 0 ∧
        Small c.p.ram ∧ c.p.ram 0x756 = 0)
      fun q c => start + 91 ≤ q ∧ RoomStart c ∧ (∀ d ∈ carried, d.2.mem (c.p.ram d.1) = true) ∧ Decimal c.p.ram ∧ L + 67 ≤ Play.left c.p.ram + q ∧
        Small c.p.ram ∧ c.p.ram 0x756 = 0 :=
  fun q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, sm, z⟩ => ((into_room_turn 1 0 0 False L 0 0 T start).mono (fun _ _ h => h)
    fun _ _ _ ⟨⟨a, b, c, d, e, _⟩, z4, z6, z3⟩ => ⟨a, b, c, d, e, ⟨z4, z3⟩, z6⟩) q₀ c₀ ⟨h1, h2, h3, h4, h5, h6, fun h => h.elim, sm.size, z, sm.player⟩

#print axioms into_room_small
#print axioms down_small
end Smb.Level.Room
