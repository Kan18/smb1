import Smb.Bound.SweepDemo
import Smb.Bound.SweepMenuLink

/-! # Delay the same handoff obligation through timeout and demo playback. -/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

theorem demo_pass {A : Claim} (sound : Delivers A)
    {rows w v T start n} (age : start+n ≤ T)
    (cert : advancesDemo rows v n w = true) :
    Passage (Hybrid start A rows) w v T n := by
  apply passage_of_check (ord := phased) menu_idle _ cert
  intro s c hc al fit h q credit
  rcases Bool.or_eq_true_iff.mp h with a | a
  · obtain ⟨t,m,sub⟩ := List.any_eq_true.mp a
    exact .inl ⟨by omega,hc,al,t,m,fit.mono sub⟩
  · exact .inr ⟨by omega,sound s c hc al fit a⟩

#print axioms demo_pass
end Smb.Bound.Sweep
