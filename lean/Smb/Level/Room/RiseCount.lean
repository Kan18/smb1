import Smb.Level.Room.Rise
import Smb.Level.Room.ClimbCount

/-!
# `rise_leg` with the game timer's count

`rise_count`: from the first handler entry with `$0E = 2` to control on top of the exit pipe the game timer loses exactly one unit, in the frame in
which `$0E` becomes 8.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Plan Smb.Level

theorem rise_count_as {v w : UInt8} (hv : v < 2) (hw : w < 3) (T start k : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Sized v w c ∧ Play.count c.p.ram = k)
      fun q c => start + 282 ≤ q ∧ Risen c ∧ Sized v w c ∧ Play.count c.p.ram + 1 = k :=
  Leg.comp ((side_count_as T start k).mono (fun _ _ h => h) fun _ _ _ h => .inl h) (climb_count_as hv hw T (start + 160) k)

/-- **From the bonus room to the surface, with the game timer**: `rise_leg`, and exactly one unit is lost. -/
theorem rise_count (T start k : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ Play.count c.p.ram = k)
    fun q c => start + 282 ≤ q ∧ Risen c ∧ Play.count c.p.ram + 1 = k := by
  intro q₀ c₀ a
  have lt := a.2.1.sizes
  exact (rise_count_as lt.1 lt.2 T start k).mono (A' := fun q c => start ≤ q ∧ Siding c ∧ Sized _ _ c ∧ Play.count c.p.ram = k) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.2⟩) q₀ c₀ ⟨a.1, a.2.1, ⟨rfl, rfl⟩, a.2.2⟩

/-- The same with a lower bound on the count. -/
theorem rise_count_le (T start k : Nat) : Leg oneOne T (fun q c => start ≤ q ∧ Siding c ∧ k ≤ Play.count c.p.ram)
    fun q c => start + 282 ≤ q ∧ Risen c ∧ k ≤ Play.count c.p.ram + 1 := by
  intro q₀ c₀ a
  exact (rise_count T start _).mono (A' := fun q c => start ≤ q ∧ Siding c ∧ Play.count c.p.ram = _) (fun _ _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2 ▸ a.2.2⟩) q₀ c₀ ⟨a.1, a.2.1, rfl⟩

#print axioms rise_count_as
#print axioms rise_count
#print axioms rise_count_le
end Smb.Level.Room
