import Smb.Level.Room.SideStart
import Smb.Level.Room.Climb

/-!
# From the bonus room of 1-1 to the first control on the surface

`rise_leg`: the side walk (`Side`, 160 charges), and the load with the way up the exit pipe (`Climb`, 122).
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Level

/-- **From the bonus room to the surface, with his size and status.** -/
theorem rise_leg_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c) fun q c => start + 282 ≤ q ∧ Risen c ∧ Sized v w c :=
  Leg.comp ((side_leg_as T start).mono (fun _ _ h => h) fun _ _ _ h => .inl h) (climb_as hv hw T (start + 160))

/-- **From the bonus room to the surface.** From the first handler entry with `$0E = 2`, every handler run is safe, whatever is pressed and however
long the game is paused, and the first control on top of the exit pipe is at least 282 charges away. -/
theorem rise_leg (T start : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Siding c) fun q c => start + 282 ≤ q ∧ Risen c := by
  intro q₀ c₀ a
  have lt := a.2.sizes
  exact (rise_leg_as lt.1 lt.2 T start).mono (A' := fun q c => start ≤ q ∧ Siding c ∧ Sized _ _ c) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) q₀ c₀ ⟨a.1, a.2, rfl, rfl⟩

#print axioms rise_leg_as
#print axioms rise_leg
end Smb.Level.Room
