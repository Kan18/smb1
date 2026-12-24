import Smb.Bound.SweepAll
import Smb.Bound.SweepEntrants
import Smb.Bound.SweepLanding

/-! # The first physically possible control cut and its complete mask handoff -/
namespace Smb.Bound.Sweep.Batches
open Smb.Plan Smb.Level Smb.Level.Pipe

theorem handed163 : at163.ready.all (whenControl handed) = true := by native_decide

theorem fast_landing {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) :
    k = 163 ∧ Landing d ∧ Has d.p.ram fastClock := by
  obtain ⟨time,adm⟩ := exact_control boot path early hit
  obtain ⟨s,fit,checked⟩ := adm.on_control hit handed163
  obtain ⟨t,h,clock⟩ := adm.on_control hit clocks
  exact ⟨time,delivers_landing s d adm.1 adm.2.1 fit checked,h.exactly clock⟩

theorem fast_control {c d : Plan.Core} {k : Nat} {E : Cls}
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ 163) (hit : control d.p.ram) :
    k = 163 ∧ d.p.ram 0x6D = 0 ∧ d.p.ram 0x86 = 40 ∧ d.p.ram 0x57 = 0 ∧
    d.p.ram 0x1D = 0 ∧ d.p.ram 0x725 = 1 ∧ d.p.ram 0x726 = 8 ∧
    d.p.ram 0x77F = 1 ∧ d.p.ram 0x776 = 0 ∧ d.p.ram 0x6E0 = 2 ∧
    CapSeed d.p.ram := by
  obtain ⟨time,p,clock⟩ := fast_landing boot path early hit
  refine ⟨time,?_,?_,?_,?_,?_,?_,?_,?_,?_,p.caps⟩
  all_goals first | exact p.layout.atByte _ _ (by decide) | exact clock.atByte _ _ (by decide)

#print axioms fast_landing
#print axioms fast_control
end Smb.Bound.Sweep.Batches
