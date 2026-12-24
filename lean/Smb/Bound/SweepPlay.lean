import Smb.Bound.SweepMenuAll
import Smb.Bound.SweepRunup

/-!
# From delayed first control to the existing opening proof

Use the checked landing on the actual machine at first control. The timer and
sprite phase from the fastest start are unnecessary for this handoff.
-/
namespace Smb.Bound.Sweep
open Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Pipe

theorem Landing.opening {d : Plan.Core} (h : Landing d) : Opening d := by
  obtain ⟨s,fit,test⟩ := h.checked
  exact fit.opening h.code h.aligned test

/-- The first control before the menu deadline satisfies the physical movement precondition. -/
theorem Late.begins {c d : Plan.Core} {k : Nat} (boot : Boot.Start c)
    (path : Until pipeSpec playable 0 c k d)
    (hit : control d.p.ram) (short : k < 478) : 163 ≤ k ∧ Begins d := by
  obtain ⟨age,h⟩ := Late.first boot path hit short
  exact ⟨age, (Landing.opening h).begins⟩

/-- For the level-exit event, follow the same execution from boot until play is interrupted
or the area changes. An early pipe entry would require a separate argument. -/
theorem Late.until_first_interruption : Leg oneOne 478 (Seed initialLayer) Batches.Disrupted := by
  have first := Late.before_first oneOne (fun _ h => (Bool.or_eq_false_iff.mp h).1)
  have normal : Leg oneOne 478 Batches.Handoff Batches.Disrupted := by
    have step := Batches.normal_leg.deadline (by decide : 478 ≤ 1058)
    rw [early_spec] at step
    exact step
  refine Leg.comp ?_ normal
  exact first.mono (fun _ _ h => h) (fun _ _ _ h => .inl ⟨h.1, Landing.opening h.2⟩)

#print axioms Late.until_first_interruption
#print axioms Late.begins
end Smb.Bound.Sweep
