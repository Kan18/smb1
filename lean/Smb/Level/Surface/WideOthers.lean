import Smb.Level.Surface.Holds

/-!
# Everyone else from the grab to the castle

For small Mario the way from the grab to the castle's door is counted in moves of `$77F` (`holds_door`), for everyone else in charges. Each move takes a charge, so the first count gives the second:
`holds_walks` is the hypothesis `DW` of `Wide.bound_1943_of_ends`, and with it `bound_of_grabs` asks for nothing behind the grab.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

/-- `Hold`, with what is needed to count charges. -/
def HoldW (k : Nat) : Smb.Level.Cls := fun q c => Hold k q c ∧ 21 ≤ q ∧ c.p.ram 0x77F ≤ 0x14

theorem phase_onto {u : UInt8} (h : u ≤ 0x14) : ∃ n, n < 21 ∧ u = phase n := by
  have t : (Smb.Abs.allBytes.all fun u => decide (0x14 < u) || (List.range 21).any fun n => u == phase n) = true := by native_decide
  have k := List.all_eq_true.1 t u (Smb.Level.Play.mem_allBytes u)
  rw [Bool.or_eq_true, decide_eq_true_eq] at k
  obtain ⟨n, hn, e⟩ := List.any_eq_true.1 (k.resolve_left (UInt8.not_lt.2 h))
  exact ⟨n, List.mem_range.1 hn, by simpa using e⟩

/-- **From any grab to the walk behind it**, in charges, at any size. -/
theorem holds_walks {X : Smb.Level.Cls} : ∀ k start m, Leg oneOne 1910 (fun q c => start ≤ q ∧ HoldW k q c ∧ m ≤ count c.p.ram)
    fun q c => start + k ≤ q ∧ Unit.Walks c ∧ m ≤ count c.p.ram ∨ Wide.Rest X q c := by
  rintro k start m q₀ c₀ ⟨hq, ⟨h, big, small⟩, hm⟩
  obtain ⟨n, hn, e⟩ := phase_onto small
  refine (holds_door (X := X) k n (q₀ - n) m).mono (fun _ _ h => h) (fun q c _ g => g.imp ?_ id) q₀ c₀ ⟨h, hm, n, Nat.le_refl _, by omega, e⟩
  rintro ⟨d, u, j, j1, j2, _⟩
  exact ⟨by omega, d.toWalks, u⟩

/-- **1943 from `Ends`.** -/
theorem bound_of_grabs {X : Smb.Level.Cls} {Y P B : Nat → Smb.Level.Cls} (A : CarriedOn X) (C : Unit.Counted Y) (F : Wide.Ends X Y P B Hold HoldW) :
    Smb.Plan.CpuCleanBound 1943 := bound_of_holds A C F holds_walks

#print axioms holds_walks
end Smb.Level.Surface.Home
