import Smb.Bound.SweepBound
import Smb.Level.Leg

/-!
# Reusable cuts in the level graph

Turn a finite sweep into a `Level.Leg` at *any* deadline. Keep the full
register and RAM information at the first cut; the continuation need not
compute the prefix again. Actual and conservatively charged clocks may
diverge, so both are retained. The outgoing index is one of T or T+1.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

/-- Class of states covered after a given conservative charge. -/
def AtLayer (w : Layer) (q : Policy) (j : Nat) (c : Plan.Core) : Prop :=
  Code cart c.p ∧ Aligned c ∧ Covered (w.after q j).ready c.p

def Seed (w : Layer) : Cls :=
  fun k c => k = 0 ∧ Code cart c.p ∧ Aligned c ∧ Covered w.ready c.p

def Cut (w : Layer) (q : Policy) (T : Nat) : Cls :=
  fun k c => ∃ j, T ≤ j ∧ j ≤ T+1 ∧ j ≤ k ∧ AtLayer w q j c

theorem boot_seed {c : Plan.Core} (h : Boot.Start c) : Seed initialLayer 0 c := by
  obtain ⟨code,fit⟩ := start_covers h
  exact ⟨rfl,code,boot_aligned h,cold,.head _,fit⟩

theorem at_safe {w : Layer} {fuel T : Nat} {ks : Keys} {j : Nat} {c : Plan.Core}
    (cert : w.cert (policy fuel ks) T = true) (before : j < T)
    (here : AtLayer w (policy fuel ks) j c) : Safe pipeSpec c := by
  intro δ _ t eq k inside _
  subst c
  obtain ⟨code,_,s,hs,fit⟩ := here
  have chk := layer_check (accepts cert j before) hs
  obtain ⟨safe,quiet,reg,_⟩ := handler chk t code fit k inside
  exact ⟨safe,reg,quiet⟩

theorem at_step {w : Layer} {fuel T : Nat} {ks : Keys} {j n : Nat} {c d : Plan.Core}
    (cert : w.cert (policy fuel ks) T = true) (before : j < T)
    (here : AtLayer w (policy fuel ks) j c) (tick : Tick pipeSpec c n d) :
    ∃ j', j < j' ∧ j' ≤ j+2 ∧ j' ≤ j+n ∧ AtLayer w (policy fuel ks) j' d := by
  obtain ⟨δ,_,t,k,rfl,done,_,rfl,price⟩ := tick
  obtain ⟨code,_,s,hs,fit⟩ := here
  have chk := layer_check (accepts cert j before) hs
  obtain ⟨_,_,_,post⟩ := handler chk t code fit k done.1
  obtain ⟨m,r⟩ := post done.2
  rcases layer_next (ks := ks) hs r with first | ⟨paid,second⟩
  · have pos : 0 < n := by rcases price with h | h <;> omega
    refine ⟨j+1,by omega,by omega,by omega,r.code,r.aligned,?_⟩
    rw [after_succ]
    exact first
  · have two : n = 2 := price.elim (fun h => (h.2 paid).elim) And.left
    refine ⟨j+2,by omega,by omega,by omega,r.code,r.aligned,?_⟩
    rw [after_succ,after_succ]
    exact second

/-- A plug-in for `Level.Leg.comp` or `Level.bound_of_graph`. The cut
cannot be used as a free exit. A full proof still needs a leg from it. -/
theorem bridge {w : Layer} {fuel T : Nat} {ks : Keys}
    (cert : w.cert (policy fuel ks) T = true) (positive : 0 < T) (deadline : Nat) :
    Leg pipeSpec deadline (Seed w) (Cut w (policy fuel ks) T) := by
  let q := policy fuel ks
  apply Leg.of_inv (fun k c => ∃ j, j < T ∧ j ≤ k ∧ AtLayer w q j c)
  · rintro _ c ⟨rfl,code,z⟩
    exact ⟨0,positive,Nat.le_refl _,code,z⟩
  · rintro _ c _ ⟨j,lt,_,here⟩
    exact at_safe cert lt here
  · rintro k c n d _ ⟨j,lt,le,here⟩ tick _
    obtain ⟨j',_,lim,price,next⟩ := at_step cert lt here tick
    rcases Nat.lt_or_ge j' T with early | late
    · exact .inl ⟨j',early,by omega,next⟩
    · exact .inr ⟨j',late,by omega,by omega,next⟩

/-- A stronger certificate: also check a predicate on *every* source
handler. This can distinguish a control entry from a transient RAM write. -/
def entryChecks (q : Policy) (pred : Node → Bool) : Nat → Layer → Bool
  | 0,_ => true
  | n+1,w =>
    let r := w.result q
    w.ready.all pred && r.1 && entryChecks q pred n r.2

theorem entry_cert {q : Policy} {pred : Node → Bool} {n : Nat} {w : Layer}
    (h : entryChecks q pred n w = true) : w.cert q n = true := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [entryChecks] at h
    obtain ⟨pre,nxt⟩ := Bool.and_eq_true_iff.mp h
    rw [Layer.cert]
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp pre).2,ih nxt⟩

theorem entry_before {q : Policy} {pred : Node → Bool} {n : Nat} {w : Layer}
    (h : entryChecks q pred n w = true) :
    ∀ j, j < n → (w.after q j).ready.all pred = true := by
  induction n generalizing w with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [entryChecks] at h
    obtain ⟨pre,nxt⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact (Bool.and_eq_true_iff.mp pre).1
    | succ j => exact ih nxt j (by omega)

theorem reached {w : Layer} {fuel T : Nat} {ks : Keys} {k : Nat} {c d : Plan.Core} {E : Cls}
    (cert : w.cert (policy fuel ks) T = true) (start : Seed w 0 c)
    (path : Until pipeSpec E 0 c k d) (early : k < T) :
    ∃ j, j ≤ k ∧ AtLayer w (policy fuel ks) j d := by
  induction path with
  | start => exact ⟨0,Nat.le_refl _,start.2⟩
  | @tick k n c d _ _ tick ih =>
    obtain ⟨j,le,z⟩ := ih (by omega)
    obtain ⟨j',_,_,p,next⟩ := at_step cert (by omega : j < T) z tick
    exact ⟨j',by omega,next⟩

/-- Definitionally the same three bytes as ControlIngress.AtControl,
without importing a particular game's simulation graph. -/
def control (r : Level.Ram) : Prop := r 0x770 = 1 ∧ r 0x772 = 3 ∧ r 0x0E = 8

theorem control_floor {fuel T : Nat} {ks : Keys} {k : Nat} {c d : Plan.Core} {E : Cls}
    (cert : entryChecks (policy fuel ks) preControl T initialLayer = true)
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d) (hit : control d.p.ram) :
    T ≤ k := by
  apply Nat.le_of_not_gt
  intro before
  obtain ⟨j,le,_,_,s,hs,fit⟩ := reached (entry_cert cert) (boot_seed boot) path (by omega)
  have no := List.all_eq_true.mp (entry_before cert j (by omega)) s hs
  simp only [preControl,Bool.or_eq_true] at no
  rcases no with (x | x) | x
  · exact fit.ne x hit.1
  · exact fit.ne x hit.2.1
  · exact fit.ne x hit.2.2

#print axioms bridge
#print axioms control_floor
end Smb.Bound.Sweep
