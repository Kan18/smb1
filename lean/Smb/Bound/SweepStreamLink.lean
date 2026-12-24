import Smb.Bound.SweepStreamDemo
import Smb.Bound.SweepMenuLink

/-! # Delay the same handoff obligation through interrupted demos and title image uploads. -/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

theorem stream_idle (rows : List Node) (s : Node) (c : Plan.Core) (fit : Fits s c.p)
    (x : waitingStream rows s = true) : NotControllable c := by
  rcases Bool.or_eq_true_iff.mp x with k | k
  · exact menu_idle s c fit k
  · exact preControl_sound s c fit (Bool.and_eq_true_iff.mp k).1

theorem stream_pass {A : Claim} (sound : Delivers A)
    {rows w v T start n} (age : start+n ≤ T)
    (cert : advancesStream rows v n w = true) :
    Passage (Hybrid start A rows) w v T n := by
  apply passage_of_check (ord := streamed) (stream_idle rows) _ cert
  intro s c hc al fit h q credit
  rcases Bool.or_eq_true_iff.mp h with a | a
  · obtain ⟨t,m,sub⟩ := List.any_eq_true.mp a
    exact .inl ⟨by omega,hc,al,t,m,fit.mono sub⟩
  · exact .inr ⟨by omega,sound s c hc al fit a⟩

#print axioms stream_pass
end Smb.Bound.Sweep
