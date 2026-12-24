import Smb.Bound.SweepArrival
import Smb.Bound.SweepFirst
import Smb.Bound.SweepDrain184

/-!
# Joining the all-history pre-control sweep to the movement proof

Arrival is a handoff to the existing opening envelope, not termination
of a run. The resulting leg still exposes every interruption and every
departure from the normal-play handler invariant.
-/
namespace Smb.Bound.Sweep.Batches
open Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Pipe

def Handoff : Cls := fun q c => 163 ≤ q ∧ Opening c

theorem to_passage {w v T n}
    (start : 163 + n ≤ T)
    (check : drain (profile phased 45000 playKeys) preControl enters v n w = true) :
    Passage Handoff w v T n := by
  apply passage_of_check (ord := phased) preControl_sound _ check
  intro s c code align fit test q price
  exact ⟨by omega,fit.opening code align test⟩

theorem first184 : Passage Handoff initialLayer at184 184 184 :=
  (landTotal.passage Handoff 163).comp (m := 21)
    (to_passage (T := 184) (by decide : 163 + 21 ≤ 184) drains184)

theorem before184 {c d : Plan.Core} {k : Nat}
    (boot : Boot.Start c) (path : Until pipeSpec playable 0 c k d)
    (early : k < 184) (hit : control d.p.ram) : 163 ≤ k ∧ Opening d := by
  have outside : NotControllable c := by
    intro atZero
    have bad := no_control (E := playable) boot .start atZero
    omega
  exact first184.first (fun _ _ h => h.2.controls) boot outside path hit early

def Disrupted : Cls := Wait 163 (fun q c =>
  Interrupted early (40 * 256) 0 0 384 q c ∨ Entry early.Off c)

theorem to_interruption {T v} (p : Passage Handoff initialLayer v T T)
    (deadline : T ≤ 1058) : Leg oneOne T (Seed initialLayer) Disrupted := by
  have normal : Leg oneOne T Handoff Disrupted := by
    have step := normal_leg.deadline deadline
    rw [early_spec] at step
    exact step
  refine Leg.comp ?_ normal
  have out : ∀ r, pipeSpec.out r = false → oneOne.out r = false :=
    fun _ h => (Bool.or_eq_false_iff.mp h).1
  exact (p.leg (fun _ _ h => by have := h.1; omega) oneOne out).mono
    (fun _ _ e => e) (fun _ _ _ e => .inl e)

theorem until_first_interruption :
    Leg oneOne 184 (Seed initialLayer) Disrupted := to_interruption first184 (by decide)

#print axioms before184
#print axioms until_first_interruption
end Smb.Bound.Sweep.Batches
