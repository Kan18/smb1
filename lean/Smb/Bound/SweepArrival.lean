import Smb.Bound.SweepOpening
import Smb.Bound.SweepAll
import Smb.Bound.SweepEntrants
import Smb.Bound.SweepWait

/-! # Exact-charge opening on the original physical input path -/
namespace Smb.Bound.Sweep.Batches
open Smb.Plan Smb.Level Smb.Level.Play Smb.Level.Pipe

theorem arrives {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) : k = 163 ∧ Opening d := by
  obtain ⟨time,adm⟩ := exact_control boot path early hit
  obtain ⟨s,fit,checked⟩ := adm.on_control hit entrants
  exact ⟨time,fit.opening adm.1 adm.2.1 checked⟩

theorem begins {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) :
    k = 163 ∧ Begins d ∧ place d.p.ram = 40 ∧ d.p.ram 0x1D = 0 ∧
    (d.p.ram 0x705 = 0 ∧ d.p.ram 0x33 = 1 ∧ d.p.ram 0x45 = 0) := by
  obtain ⟨time,o⟩ := arrives boot path early hit
  exact ⟨time,o.begins,o.place_ground.1,o.launch_state.2,o.launch_state.1⟩

theorem fast_phase {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) :
    d.p.ram 0x77F = 1 ∧ d.p.ram 0x776 = 0 ∧ d.p.ram 0x6E0 = 2 := by
  obtain ⟨_,adm⟩ := exact_control boot path early hit
  obtain ⟨s,fit,checked⟩ := adm.on_control hit clocks
  have b := fit.exactly checked
  exact ⟨b.atByte _ _ (by decide),b.atByte _ _ (by decide),b.atByte _ _ (by decide)⟩

/-- The existing opening envelope can consume the result immediately.
This leg ends on an interruption; it does not discharge interruptions
or assert the absence of a pipe on its own. -/
theorem normal_leg :
    Leg early.spec 1058 (fun q c => 163 ≤ q ∧ Opening c)
      (Wait 163 (fun q c => Interrupted early (40 * 256) 0 0 384 q c ∨ Entry early.Off c)) :=
  (wait_from_zero opening 163).mono
    (fun _ _ h => ⟨h.1,h.2.begins⟩) (fun _ _ _ h => h)

#print axioms fast_phase
#print axioms normal_leg
#print axioms begins
end Smb.Bound.Sweep.Batches
