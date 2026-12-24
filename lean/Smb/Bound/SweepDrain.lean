import Smb.Bound.SweepDrainCheck
import Smb.Bound.SweepFence

/-!
# Stop at each actual control entrance, not at an assumed common time

A timed sweep may discharge a ready row into a downstream class. The
class must hold for the actual arrival time (which may be later than
the sweep's price), and the *entire* discharged row must be covered.
All other rows, including all delayed returns, remain in the scan.

This lets the same physical lemma prove the title clock, then carry
slower menus up to a chosen deadline, without simulating gameplay
branches as if they were still in the menu.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

/-- `n+1` is the remaining conservative time. A row may be transferred
only with an admission for *all* compatible actual charges. -/
def Route (S : Spec) (E : Cls) (v : Layer) (T : Nat) : Nat → Plan.Core → Prop
  | 0,c => Admitted v.later c
  | 1,c => Admitted v.ready c
  | n+2,c => (∀ q, T ≤ q+n+1 → E q c) ∨
      (NotControllable c ∧ Safe S c ∧ ∀ k d, Tick S c k d →
        Route S E v T (n+1) d ∨ (k = 2 ∧ Route S E v T n d))

def Passage (E : Cls) (w v : Layer) (T n : Nat) : Prop :=
  ∀ (S : Spec), (∀ r, pipeSpec.out r = false → S.out r = false) →
  (∀ c, Admitted w.ready c → Route S E v T (n+1) c) ∧
  (∀ c, Admitted w.later c → Route S E v T n c)

theorem passage_of_check {ord : Order} {w v : Layer} {fuel T n : Nat} {ks : Keys}
    {E : Cls} {keep exit : Node → Bool}
    (waiting : ∀ s (c : Plan.Core), Fits s c.p → keep s = true → NotControllable c)
    (sound : ∀ s (c : Plan.Core), Code cart c.p → Aligned c → Fits s c.p →
        exit s = true → ∀ q, T ≤ q+n → E q c)
    (h : drain (profile ord fuel ks) keep exit v n w = true) : Passage E w v T n := by
  intro S out
  induction n generalizing w with
  | zero =>
    rw [drain] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    constructor
    · rintro c ⟨code,align,z⟩
      exact ⟨code,align,covered_up a z⟩
    · rintro c ⟨code,align,z⟩
      exact ⟨code,align,covered_up b z⟩
  | succ n ih =>
    rw [drain] at h
    obtain ⟨testHere,next⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨admit,valid⟩ := Bool.and_eq_true_iff.mp testHere
    obtain ⟨ready,later⟩ := ih (fun s c code al fit x q bound =>
      sound s c code al fit x q (by omega)) next
    constructor
    · rintro c ⟨code,aligned,s,hs,fit⟩
      rw [Route]
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp admit s hs) with k | x
      · right
        have hm : s ∈ (pending w keep).ready := List.mem_filter.mpr ⟨hs,k⟩
        have chk := layer_checkWith (ord := ord) valid hm
        refine ⟨waiting _ _ fit k,?_,?_⟩
        · intro δ _ t eq m inside _
          subst c
          obtain ⟨safe,quiet,reg,_⟩ := handlerWith chk t code fit m inside
          exact ⟨safe,reg,out _ quiet⟩
        · rintro cost d ⟨δ,_,t,m,rfl,done,_,rfl,price⟩
          obtain ⟨_,_,_,post⟩ := handlerWith chk t code fit m done.1
          obtain ⟨b,r⟩ := post done.2
          rcases layer_crossWith (ord := ord) (ks := ks) hm r with a | ⟨paid,b⟩
          · exact .inl (ready _ ⟨r.code,r.aligned,a⟩)
          · have two : cost = 2 := price.elim (fun h => (h.2 paid).elim) And.left
            exact .inr ⟨two,later _ ⟨r.code,r.aligned,b⟩⟩
      · exact .inl (sound s c code aligned fit x)
    · rintro c ⟨code,aligned,covered⟩
      exact ready c ⟨code,aligned,carry _ (pending w keep) covered⟩

theorem Fence.passage {w v n} (h : Fence NotControllable w v n) (E : Cls) (T : Nat) :
    Passage E w v T n := by
  intro S out
  obtain ⟨a,b⟩ := h S out
  have lift : ∀ j c, Lands S NotControllable v j c → Route S E v T j c := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro c z
      match j with
      | 0 => exact z
      | 1 => exact z
      | j+2 =>
        rw [Lands] at z
        rw [Route]
        refine .inr ⟨z.2.1,z.1,?_⟩
        intro k d t
        rcases z.2.2 k d t with r | ⟨cost,r⟩
        · exact .inl (ih (j+1) (by omega) _ r)
        · exact .inr ⟨cost,ih j (by omega) _ r⟩
  exact ⟨fun c z => lift _ c (a c z),fun c z => lift _ c (b c z)⟩

theorem Passage.comp {E w v u T n m} (h : Passage E w v T n)
    (h' : Passage E v u (T+m) m) : Passage E w u (T+m) (n+m) := by
  intro S out
  obtain ⟨ready,later⟩ := h S out
  obtain ⟨ready',later'⟩ := h' S out
  have pass : ∀ j c, Route S E v T j c → Route S E u (T+m) (m+j) c := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro c z
      match j with
      | 0 => exact later' _ z
      | 1 => exact ready' _ z
      | j+2 =>
        rw [Route] at z
        rw [← Nat.add_assoc,Route]
        rcases z with x | ⟨idle,safe,next⟩
        · exact .inl (fun q e => x q (by omega))
        · refine .inr ⟨idle,safe,?_⟩
          intro k d t
          rcases next k d t with r | ⟨cost,r⟩
          · exact .inl (ih (j+1) (by omega) _ r)
          · exact .inr ⟨cost,ih j (by omega) _ r⟩
  constructor
  · intro c z
    rw [Nat.add_comm n m,Nat.add_assoc]
    exact pass _ _ (ready _ z)
  · intro c z
    rw [Nat.add_comm n m]
    exact pass _ _ (later _ z)

/-- At a deadline T no *remaining* mask needs certification. Any
transfer before T has to enter the actual exit class: reaching an
unproved final frontier early is not an option. -/
theorem Passage.leg {E w v T} (h : Passage E w v T T)
    (outside : ∀ c, Seed w 0 c → ¬ E 0 c)
    (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) :
    Leg S T (Seed w) E := by
  let I : Cls := fun k c => ¬ E k c ∧ ∃ j, T+1 ≤ k+j ∧ Route S E v T j c
  apply Leg.of_inv I
  · rintro _ c ⟨rfl,z⟩
    exact ⟨outside _ ⟨rfl,z⟩,T+1,by omega,(h S out).1 _ z⟩
  · rintro k c lt ⟨no,j,b,r⟩
    match j with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at r
      exact (r.resolve_left fun x => no (x k (by omega))).2.1
  · rintro k c p d lt ⟨no,j,b,r⟩ tick _
    by_cases e : E (k+p) d
    · exact .inr e
    left
    refine ⟨e,?_⟩
    have cost := tick.pos
    match j with
    | 0 => omega
    | 1 => omega
    | j+2 =>
      rw [Route] at r
      have next := (r.resolve_left fun x => no (x k (by omega))).2.2 _ _ tick
      rcases next with a | ⟨two,b⟩
      · exact ⟨j+1,by omega,a⟩
      · exact ⟨j,by omega,b⟩

#print axioms passage_of_check
#print axioms Passage.comp
#print axioms Passage.leg
end Smb.Bound.Sweep
