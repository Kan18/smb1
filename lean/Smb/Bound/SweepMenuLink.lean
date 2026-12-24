import Smb.Bound.SweepMenu
import Smb.Bound.SweepHybrid

/-!
# Connecting the timed and time-independent menu proofs

No requirement that all players leave the menu at the same time. The
invariant also permits indefinite pause, provided every finite prefix
is safe. A delayed row may not take a shortcut through the charge proof.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

theorem menu_idle (s : Node) (c : Plan.Core) (fit : Fits s c.p)
    (x : waitingMenu s = true) : NotControllable c :=
  fun h => fit.ne x h.1

def Delivers (A : Claim) : Prop :=
  ∀ s (c : Plan.Core), Code cart c.p → Aligned c → Fits s c.p → handed s = true → A c

theorem menu_pass {A : Claim} (sound : Delivers A)
    {rows w v T start n} (age : start+n ≤ T)
    (cert : advancesMenu rows v n w = true) :
    Passage (Hybrid start A rows) w v T n := by
  apply passage_of_check (ord := phased) menu_idle _ cert
  intro s c hc al fit h q credit
  rcases Bool.or_eq_true_iff.mp h with a | a
  · obtain ⟨t,m,sub⟩ := List.any_eq_true.mp a
    exact .inl ⟨by omega,hc,al,t,m,fit.mono sub⟩
  · exact .inr ⟨by omega,sound s c hc al fit a⟩

theorem menu_closure {A : Claim} (sound : Delivers A)
    {src dst} (cert : closesAll lateZone handed src dst = true) :
    Trapped A src dst := trapped_of_closes sound cert

#print axioms menu_pass
#print axioms menu_closure
end Smb.Bound.Sweep
