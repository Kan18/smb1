import Smb.Bound.SweepSegments

/-!
# Preserving the first-control machine through a batch boundary

A bound alone says little about the state at equality. Here an exact
deadline hit carries a specific *verified* final mask, the cartridge,
and equality of P with its saved copy. This rules out manufacturing a
cross-segment witness by swapping two runs at the same game phase.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

def Admitted (rows : List Node) (c : Plan.Core) :=
  Code cart c.p ∧ Aligned c ∧ Covered rows c.p

/-- Remaining cost *plus one*. Zero denotes the later layer, one the
ready layer. Charging two is possible only on a genuine two-cost tick;
undercharging a real slow run is harmless. -/
def Lands (S : Spec) (A : Claim) (dst : Layer) : Nat → Plan.Core → Prop
  | 0,c => Admitted dst.later c
  | 1,c => Admitted dst.ready c
  | n+2,c => Safe S c ∧ A c ∧ ∀ k d, Tick S c k d →
      Lands S A dst (n+1) d ∨ (k = 2 ∧ Lands S A dst n d)

def Fence (A : Claim) (w v : Layer) (n : Nat) : Prop :=
  ∀ (S : Spec), (∀ r, pipeSpec.out r = false → S.out r = false) →
  (∀ c, Admitted w.ready c → Lands S A v (n+1) c) ∧
  (∀ c, Admitted w.later c → Lands S A v n c)

theorem fence_of_check {ord : Order} {w v : Layer} {fuel n : Nat} {ks : Keys}
    {A : Claim} {test : Node → Bool}
    (sound : ∀ (s : Node) (c : Plan.Core), Fits s c.p → test s = true → A c)
    (h : batch (profile ord fuel ks) test v n w = true) : Fence A w v n := by
  intro S out
  induction n generalizing w with
  | zero =>
    rw [batch] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    constructor
    · rintro c ⟨code,align,z⟩
      exact ⟨code,align,covered_up a z⟩
    · rintro c ⟨code,align,z⟩
      exact ⟨code,align,covered_up b z⟩
  | succ n ih =>
    rw [batch] at h
    obtain ⟨testHere,next⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨admit,valid⟩ := Bool.and_eq_true_iff.mp testHere
    obtain ⟨ready,later⟩ := ih next
    constructor
    · rintro c ⟨code,_,s,hs,fit⟩
      have chk := layer_checkWith (ord := ord) valid hs
      rw [Lands]
      refine ⟨?_,sound _ _ fit (List.all_eq_true.mp admit s hs),?_⟩
      · intro δ _ t eq m inside _
        subst c
        obtain ⟨safe,quiet,reg,_⟩ := handlerWith chk t code fit m inside
        exact ⟨safe,reg,out _ quiet⟩
      · rintro k d ⟨δ,_,t,m,rfl,done,_,rfl,price⟩
        obtain ⟨_,_,_,post⟩ := handlerWith chk t code fit m done.1
        obtain ⟨b,r⟩ := post done.2
        rcases layer_crossWith (ord := ord) (ks := ks) hs r with a | ⟨paid,b⟩
        · exact .inl (ready _ ⟨r.code,r.aligned,a⟩)
        · have two : k = 2 := price.elim (fun h => (h.2 paid).elim) And.left
          exact .inr ⟨two,later _ ⟨r.code,r.aligned,b⟩⟩
    · rintro c ⟨code,aligned,covered⟩
      exact ready c ⟨code,aligned,carry _ _ covered⟩

theorem Fence.comp {A w v u n m} (h : Fence A w v n) (h' : Fence A v u m) :
    Fence A w u (n+m) := by
  intro S out
  obtain ⟨ready,later⟩ := h S out
  obtain ⟨ready',later'⟩ := h' S out
  have pass : ∀ j c, Lands S A v j c → Lands S A u (m+j) c := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro c z
      match j with
      | 0 => exact later' _ z
      | 1 => exact ready' _ z
      | j+2 =>
        rw [Lands] at z
        rw [← Nat.add_assoc, Lands]
        refine ⟨z.1,z.2.1,?_⟩
        intro k d t
        rcases z.2.2 k d t with r | ⟨cost,r⟩
        · exact .inl (ih (j+1) (by omega) _ r)
        · exact .inr ⟨cost,ih j (by omega) _ r⟩
  constructor
  · intro c z
    rw [Nat.add_comm n m,Nat.add_assoc]
    exact pass _ _ (ready _ z)
  · intro c z
    rw [Nat.add_comm n m]
    exact pass _ _ (later _ z)

/-- Exit for a downstream leg. The conservative elapsed time can be
strictly below the actual time; delayed rows cannot start until n+1. -/
def Mature (v : Layer) (n : Nat) : Cls := fun k c =>
  (n ≤ k ∧ Admitted v.ready c) ∨ (n + 1 ≤ k ∧ Admitted v.later c)

theorem Fence.leg {A w v n} (h : Fence A w v n) (positive : 0 < n)
    (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    (deadline : Nat) : Leg S deadline (Seed w) (Mature v n) := by
  let I : Cls := fun k c => ∃ j, n+1 ≤ k+(j+2) ∧ Lands S A v (j+2) c
  have split : ∀ j k c, n+1 ≤ k+j → Lands S A v j c → I k c ∨ Mature v n k c := by
    intro j k c e l
    match j with
    | 0 => exact .inr (.inr ⟨by omega,l⟩)
    | 1 => exact .inr (.inl ⟨by omega,l⟩)
    | j+2 => exact .inl ⟨j,e,l⟩
  apply Leg.of_inv I
  · rintro _ c ⟨rfl,z⟩
    have init := (h S out).1 c z
    refine ⟨n-1,by omega,?_⟩
    rwa [show n-1+2 = n+1 by omega]
  · rintro _ c _ ⟨j,_,l⟩
    rw [Lands] at l
    exact l.1
  · rintro k c p d _ ⟨j,e,l⟩ tick _
    rw [Lands] at l
    have cost := tick.pos
    rcases l.2.2 _ _ tick with a | ⟨two,b⟩
    · exact split (j+1) _ _ (by omega) a
    · exact split j _ _ (by omega) b

theorem Fence.initial {v n} (h : Fence NotControllable initialLayer v n)
    {c : Plan.Core} (boot : Boot.Start c) : Lands pipeSpec NotControllable v (n+1) c := by
  obtain ⟨_,z⟩ := boot_seed boot
  exact (h pipeSpec (fun _ g => g)).1 _ z

theorem exact_or_later {S : Spec} {v : Layer} {c d k n}
    (path : Chain S c k d) (beginning : Lands S NotControllable v (n+1) c)
    (early : k ≤ n) (hit : control d.p.ram) : k = n ∧ Admitted v.ready d := by
  induction path generalizing n with
  | nil =>
    cases n with
    | zero => exact ⟨rfl,beginning⟩
    | succ n =>
      rw [Lands] at beginning
      exact (beginning.2.1 hit).elim
  | @cons c d e p k t rest ih =>
    have pos := t.pos
    cases n with
    | zero => omega
    | succ n =>
      rw [Lands] at beginning
      rcases beginning.2.2 _ _ t with one | ⟨two,second⟩
      · obtain ⟨price,post⟩ := ih one (by omega) hit
        exact ⟨by omega,post⟩
      · cases n with
        | zero => omega
        | succ n =>
          obtain ⟨price,post⟩ := ih second (by omega) hit
          exact ⟨by omega,post⟩

theorem Fence.equality_case {v n k} {c d : Plan.Core} {E : Cls}
    (h : Fence NotControllable initialLayer v n)
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d)
    (early : k ≤ n) (hit : control d.p.ram) :
    k = n ∧ Admitted v.ready d :=
  exact_or_later (.of_until path) (h.initial boot) early hit

#print axioms fence_of_check
#print axioms Fence.leg
#print axioms Fence.equality_case
end Smb.Bound.Sweep
