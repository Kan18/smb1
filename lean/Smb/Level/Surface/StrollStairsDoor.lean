import Smb.Level.Surface.StrollStairsFrame
import Smb.Level.Surface.StrollStairsTail

/-!
# From a low grab to the door, with the screen's left edge from `$B67` to `$B6A`

`low_back_door`: 124 moves of `$77F`. He comes off the pole into the stairs in front of it and walks through them; the castle's door is far away.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- **From a low grab to the door: 124 moves of `$77F`**, with the screen's left edge from `$B67` to `$B6A`. -/
theorem low_back_door (N E m : Nat) : Leg oneOne 1910 (fun q c => LowBack c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 124) E q c.p.ram := by
  rintro q c ⟨h, h2⟩
  obtain ⟨l, b⟩ := h.start
  exact back_leg back_tail l N E m q c ⟨b, h2⟩

#print axioms low_back_door
end Smb.Level.Surface.Home
