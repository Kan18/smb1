import Smb.Bound.SweepLeg

/-!
# Stitching independently checked batches

A long proof need not be a single native evaluation. At a boundary the
producer proposes *two* masks: handlers that are ready now, and handlers
that reached the real area clear and are ready one charge later. All
partial branches and both masks are checked before exporting a segment.
Segments compose in the kernel, without re-evaluating predecessor batches.

This interface is deliberately independent of how the proposed masks
were obtained. It also allows different widening keys or budgets in each
batch. In particular a checkpoint imported from a text file is a hint,
not an axiom about the console.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

theorem covered_up {dst src : List Node} {p : Plain}
    (chk : containsAll dst src = true) (h : Covered src p) : Covered dst p := by
  obtain ⟨s,hs,f⟩ := h
  obtain ⟨b,hb,inc⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk s hs)
  exact ⟨b,hb,f.mono inc⟩

/-- A physical path described from the front. `appendTick` converts the
project's snoc-based `Until` paths. -/
inductive Chain (S : Spec) : Plan.Core → Nat → Plan.Core → Prop
  | nil (c) : Chain S c 0 c
  | cons {c d e n k} : Tick S c n d → Chain S d k e → Chain S c (n+k) e

theorem Chain.appendTick {S : Spec} {c d e n k}
    (h : Chain S c n d) (step : Tick S d k e) : Chain S c (n+k) e := by
  induction h with
  | nil => simpa using Chain.cons step (.nil _)
  | cons ht _ ih => rw [Nat.add_assoc]; exact .cons ht (ih step)

theorem Chain.of_until {S : Spec} {E : Cls} {c d n}
    (h : Until S E 0 c n d) : Chain S c n d := by
  induction h with
  | start => exact .nil _
  | tick _ _ step ih => exact ih.appendTick step

/-- An entry assertion may be selected for each use of this theorem. -/
abbrev Claim := Plan.Core → Prop

def UpTo (S : Spec) (A : Claim) (n : Nat) (c : Plan.Core) : Prop :=
  ∀ {j d}, Chain S c j d → j < n → Safe S d ∧ A d

theorem UpTo.step {S : Spec} {A : Claim} {c d n k}
    (h : UpTo S A n c) (t : Tick S c k d) : UpTo S A (n-k) d := by
  intro j e chain early
  exact h (.cons t chain) (by omega)

def Future (S : Spec) (A : Claim) (n : Nat) (w : Layer) : Prop :=
  (∀ c : Plan.Core, Code cart c.p → Aligned c → Covered w.ready c.p → UpTo S A n c) ∧
  (∀ c : Plan.Core, Code cart c.p → Aligned c → Covered w.later c.p → UpTo S A (n-1) c)

def Segment (A : Claim) (w v : Layer) (n : Nat) : Prop :=
  ∀ (S : Spec), (∀ r, pipeSpec.out r = false → S.out r = false) →
    ∀ k, Future S A k v → Future S A (n+k) w

theorem Segment.comp {A w v u n m} (h : Segment A w v n) (h' : Segment A v u m) :
    Segment A w u (n+m) := by
  intro S ok k tail
  rw [Nat.add_assoc]
  exact h S ok _ (h' S ok _ tail)

theorem future_zero (S : Spec) (A : Claim) (w : Layer) : Future S A 0 w := by
  constructor <;> intro c _ _ _ j d _ lt <;> omega

theorem future_step {ord : Order} {w : Layer} {fuel : Nat} {ks : Keys} {S : Spec} {A : Claim} {k : Nat}
    (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    (valid : (w.result (profile ord fuel ks)).1 = true)
    (atEntry : ∀ c : Plan.Core, Covered w.ready c.p → A c)
    (future : Future S A k (w.result (profile ord fuel ks)).2) :
    Future S A (k+1) w := by
  constructor
  · intro c code aligned covered j d chain early
    have claim := atEntry c covered
    obtain ⟨s,hs,fit⟩ := covered
    have chk := layer_checkWith (ord := ord) valid hs
    cases chain with
    | nil =>
      refine ⟨?_,claim⟩
      intro δ _ t eq m inside _
      subst c
      obtain ⟨safe,quiet,reg,_⟩ := handlerWith chk t code fit m inside
      exact ⟨safe,reg,out _ quiet⟩
    | cons tick tail =>
      obtain ⟨δ,_,t,m,rfl,done,_,rfl,price⟩ := tick
      obtain ⟨_,_,_,post⟩ := handlerWith chk t code fit m done.1
      obtain ⟨b,r⟩ := post done.2
      rcases layer_crossWith (ord := ord) (ks := ks) hs r with a | ⟨paid,b⟩
      · apply future.1 _ r.code r.aligned a tail
        rcases price with h | h <;> omega
      · apply future.2 _ r.code r.aligned b tail
        rcases price with h | h
        · exact (h.2 paid).elim
        · omega
  · intro c code aligned covered
    rw [Nat.add_sub_cancel]
    exact future.1 _ code aligned (carry _ _ covered)

theorem segment_of_check {ord : Order} {w v : Layer} {fuel n : Nat} {ks : Keys}
    {A : Claim} {test : Node → Bool}
    (sound : ∀ (s : Node) (c : Plan.Core), Fits s c.p → test s = true → A c)
    (h : batch (profile ord fuel ks) test v n w = true) : Segment A w v n := by
  intro S out k future
  induction n generalizing w with
  | zero =>
    rw [batch] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rw [Nat.zero_add]
    exact ⟨fun _ code aligned z => future.1 _ code aligned (covered_up a z),
      fun _ code aligned z => future.2 _ code aligned (covered_up b z)⟩
  | succ n ih =>
    rw [batch] at h
    obtain ⟨testHere,next⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨admit,valid⟩ := Bool.and_eq_true_iff.mp testHere
    rw [Nat.succ_add]
    refine future_step (ord := ord) out valid ?_ (ih next)
    rintro c ⟨s,hs,fit⟩
    exact sound s c fit (List.all_eq_true.mp admit s hs)

def NotControllable (c : Plan.Core) := ¬ control c.p.ram

theorem preControl_sound (s : Node) (c : Plan.Core) (fit : Fits s c.p)
    (before : preControl s = true) : NotControllable c := by
  intro hit
  simp only [preControl,Bool.or_eq_true] at before
  rcases before with (x | x) | x
  · exact fit.ne x hit.1
  · exact fit.ne x hit.2.1
  · exact fit.ne x hit.2.2

theorem Segment.from_boot {A v n} (seg : Segment A initialLayer v n)
    {S : Spec} (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    {c : Plan.Core} (h : Boot.Start c) : UpTo S A n c := by
  obtain ⟨code,fit⟩ := start_covers h
  exact (seg S out 0 (future_zero _ _ _)).1 c code (boot_aligned h) ⟨cold,.head _,fit⟩

theorem Segment.before_control {v n k} {c d : Plan.Core} {E : Cls}
    (seg : Segment NotControllable initialLayer v n)
    (boot : Boot.Start c) (path : Until pipeSpec E 0 c k d) (hit : control d.p.ram) :
    n ≤ k := by
  apply Nat.le_of_not_gt
  intro early
  have h : UpTo pipeSpec NotControllable n c := seg.from_boot (S := pipeSpec) (fun _ z => z) boot
  exact (h (.of_until path) early).2 hit

theorem Segment.bound {A v n} (seg : Segment A initialLayer v n)
    (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) : S.Bound (32+n+1) := by
  apply Hardware.timed S (fun k c => UpTo S A (n-k) c) n
  · exact fun _ boot => seg.from_boot out boot
  · intro k t lt haveIt j inside clean
    have hold := (haveIt (.nil _) (by omega)).1
    exact hold _ t rfl j inside clean
  · intro k t lt haveIt j done clean
    by_cases clear : t.Clears j
    · have tick : Tick S t.core 2 (enterCore (Plan.Mach.run j t).core) :=
        ⟨_,_,t,j,rfl,done,clean,rfl,.inr ⟨rfl,clear⟩⟩
      exact ⟨k+2,.inr ⟨by omega,clear⟩,by rw [← Nat.sub_sub]; exact haveIt.step tick⟩
    · have tick : Tick S t.core 1 (enterCore (Plan.Mach.run j t).core) :=
        ⟨_,_,t,j,rfl,done,clean,rfl,.inl ⟨rfl,clear⟩⟩
      exact ⟨k+1,.inl (by omega),by rw [← Nat.sub_sub]; exact haveIt.step tick⟩

#print axioms segment_of_check
#print axioms Segment.bound
end Smb.Bound.Sweep
