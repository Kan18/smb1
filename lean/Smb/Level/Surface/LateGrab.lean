import Smb.Level.Surface.WideOthers
import Smb.Level.Surface.WideClose

/-!
# A cheap grab that comes late

A grab costs 124 frames or more, but for a high one with the screen far behind him (`Kind.highBackEdge`, 61). That is enough if it comes late. `Paid`: it is known to be enough, either by the moves of `$77F` and the timer
(`1731 ≤ n + count + k`), or by the charges and the timer (`1770 ≤ q + k + count`). `paid_rest`: from there to a node of `Rest`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Unit
open Smb.Level.Surface.Home (Hold HoldW holds_door holds_walks)

variable {X : Smb.Level.Cls} {q : Nat} {c : Plan.Core}

/-- By the moves. -/
def PaidByMoves (q : Nat) (c : Plan.Core) : Prop := 1246 ≤ q ∧ ∃ k, Hold k q c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram + k
/-- By the charges. -/
def PaidByCharges (q : Nat) (c : Plan.Core) : Prop :=
  1254 ≤ q ∧ 10000 ≤ left c.p.ram + q ∧ (c.p.ram 0x787).toNat ≤ 24 ∧ ∃ k, HoldW k q c ∧ 1770 ≤ q + k + count c.p.ram
/-- **The grab came late enough.** -/
def Paid : Smb.Level.Cls := fun q c => PaidByMoves q c ∨ PaidByCharges q c

theorem by_moves : Leg oneOne 1910 PaidByMoves (Rest X) := by
  refine Leg.comp (B := fun q c => 1246 ≤ q ∧ Door c ∧ ∃ n, n + 19 ≤ q ∧ c.p.ram 0x77F = phase n ∧ 1731 ≤ n + count c.p.ram) ?_ door_sharp
  rintro q₀ c₀ ⟨lo, w, o, n, n1, n2, n3⟩
  refine ((holds_door w n 19 (count c₀.p.ram)).since (start := 1246)).mono (fun _ _ h => h) (fun q c _ ⟨lo, h⟩ => h.imp ?_ id) q₀ c₀
    ⟨lo, o, Nat.le_refl _, n, Nat.le_refl _, n1, n2⟩
  rintro ⟨d, k, m, m1, m2, m3⟩
  exact ⟨lo, d, m, m2, m3, by omega⟩

theorem by_charges : Leg oneOne 1910 PaidByCharges (Rest X) := by
  rintro q₀ c₀ ⟨lo, l, k24, k, o, n⟩
  unfold Play.left at l
  refine Leg.comp (B := fun q c => 1254 ≤ q ∧ Unit.Walks c ∧ 1770 ≤ q + count c.p.ram ∧ 9600 ≤ left c.p.ram + q)
    ((holds_walks k q₀ (count c₀.p.ram)).mono (A' := fun q c => q = q₀ ∧ c = c₀) (by rintro _ _ ⟨rfl, rfl⟩; exact ⟨Nat.le_refl _, o, Nat.le_refl _⟩) fun q c _ h => h.imp ?_ id)
    door_far q₀ c₀ ⟨rfl, rfl⟩
  rintro ⟨h4, d, h5⟩
  simp only [Play.left]
  exact ⟨by omega, d, by omega, by omega⟩

theorem paid_rest : Leg oneOne 1910 Paid (Rest X) := by_moves.or by_charges

/-- **With the late grabs beside the others** the two legs behind a grab are as they were. -/
theorem door_or_paid (k N E m : Nat) : Leg oneOne 1910 (fun q c => (Hold k q c ∨ Paid q c) ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Door c ∧ m ≤ count c.p.ram ∧ Phased (N + k) E q c.p.ram ∨ Rest X q c := by
  rintro q c ⟨h | h, a⟩
  · exact holds_door k N E m q c ⟨h, a⟩
  · exact paid_rest.mono (fun _ _ h => h) (fun _ _ _ h => .inr h) q c h

theorem walks_or_paid (k start m : Nat) : Leg oneOne 1910 (fun q c => start ≤ q ∧ (HoldW k q c ∨ Paid q c) ∧ m ≤ count c.p.ram)
    fun q c => start + k ≤ q ∧ Unit.Walks c ∧ m ≤ count c.p.ram ∨ Rest X q c := by
  rintro q c ⟨a, h | h, b⟩
  · exact holds_walks k start m q c ⟨a, h, b⟩
  · exact paid_rest.mono (fun _ _ h => h) (fun _ _ _ h => .inr h) q c h

#print axioms paid_rest
end Smb.Level.Surface.Wide
