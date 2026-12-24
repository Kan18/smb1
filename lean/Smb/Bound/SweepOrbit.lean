import Smb.Bound.SweepClosure
import Smb.Bound.SweepFence

/-!
# Reusable, time-independent handler closure

A checked set of RAM masks may represent an arbitrarily long loop. Each
source must cover every clean prefix and every returning edge. An output
can leave the set only with a checked certificate for the next leg. No
assumption of eventual return or eventual exit from the loop is needed.

The source may be split across independently checked files. The target
stays fixed: different chunks cannot disagree about the invariant.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

def acceptsRow (dst : List Node) (exit : Node → Bool) (s : Node) :=
  (dst.any fun t => s.sub t) || exit s

def closed (q : Policy) (exit : Node → Bool) (src dst : List Node) : Bool :=
  let r := (Layer.mk src []).result q
  r.1 && (r.2.ready ++ r.2.later).all (acceptsRow dst exit)

def Trapped (A : Claim) (src dst : List Node) : Prop :=
  ∀ (S : Spec), (∀ r, pipeSpec.out r = false → S.out r = false) →
  ∀ c, Admitted src c → Safe S c ∧
    ∀ k d, Tick S c k d → Admitted dst d ∨ A d

theorem trapped_of_check {ord : Order} {A : Claim} {exit : Node → Bool}
    {fuel : Nat} {ks : Keys} {src dst : List Node}
    (sound : ∀ s (c : Plan.Core), Code cart c.p → Aligned c → Fits s c.p → exit s = true → A c)
    (check : closed (profile ord fuel ks) exit src dst = true) : Trapped A src dst := by
  let w := Layer.mk src []
  let v := (w.result (profile ord fuel ks)).2
  obtain ⟨valid,post⟩ := Bool.and_eq_true_iff.mp check
  intro S out c adm
  obtain ⟨code,_,s,hs,fit⟩ := adm
  have mem : s ∈ w.ready := hs
  have chk := layer_checkWith (ord := ord) valid mem
  constructor
  · intro δ _ t eq m inside _
    subst c
    obtain ⟨safe,quiet,reg,_⟩ := handlerWith chk t code fit m inside
    exact ⟨safe,reg,out _ quiet⟩
  · rintro k d ⟨δ,_,t,m,rfl,done,_,rfl,_⟩
    obtain ⟨_,_,_,ret⟩ := handlerWith chk t code fit m done.1
    obtain ⟨b,r⟩ := ret done.2
    have covered : Covered (v.ready ++ v.later) (enterCore (Plan.Mach.run m t).core).p := by
      rcases layer_crossWith (ord := ord) (ks := ks) mem r with ⟨x,hx,h⟩ | ⟨_,x,hx,h⟩
      · exact ⟨x,List.mem_append_left _ hx,h⟩
      · exact ⟨x,List.mem_append_right _ hx,h⟩
    obtain ⟨x,hx,h⟩ := covered
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp post x hx) with back | fin
    · obtain ⟨y,hy,le⟩ := List.any_eq_true.mp back
      exact .inl ⟨r.code,r.aligned,y,hy,h.mono le⟩
    · exact .inr (sound x _ r.code r.aligned h fin)

theorem trapped_of_closes {choose : Strategy} {A : Claim} {exit : Node → Bool}
    {src dst : List Node}
    (sound : ∀ s (c : Plan.Core), Code cart c.p → Aligned c → Fits s c.p → exit s = true → A c)
    (check : closesAll choose exit src dst = true) : Trapped A src dst := by
  intro S out c adm
  obtain ⟨code,_,s,hs,fit⟩ := adm
  have valid := List.all_eq_true.mp check s hs
  unfold closes at valid
  obtain ⟨accepted,post⟩ := Bool.and_eq_true_iff.mp valid
  have chk : Check s (choose s).2 (choose s).1 := accepted
  constructor
  · intro δ _ t eq m inside _
    subst c
    obtain ⟨safe,quiet,reg,_⟩ := handlerWith chk t code fit m inside
    exact ⟨safe,reg,out _ quiet⟩
  · rintro k d ⟨δ,_,t,m,rfl,done,_,rfl,_⟩
    obtain ⟨_,_,_,ret⟩ := handlerWith chk t code fit m done.1
    obtain ⟨b,r⟩ := ret done.2
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp post b r.mem) with back | fin
    · obtain ⟨y,hy,le⟩ := List.any_eq_true.mp back
      exact .inl ⟨r.code,r.aligned,y,hy,r.fit.mono le⟩
    · exact .inr (sound _ _ r.code r.aligned r.fit fin)

theorem Trapped.append {A src src' dst}
    (h : Trapped A src dst) (g : Trapped A src' dst) : Trapped A (src ++ src') dst := by
  rintro S out c ⟨code,al,s,m,fit⟩
  rcases List.mem_append.mp m with i | i
  · exact h S out c ⟨code,al,s,i,fit⟩
  · exact g S out c ⟨code,al,s,i,fit⟩

theorem Trapped.cover {A src src' dst}
    (h : Trapped A src dst) (le : containsAll src src' = true) : Trapped A src' dst := by
  rintro S out c ⟨code,al,m⟩
  exact h S out c ⟨code,al,covered_up le m⟩

def Stay (rows : List Node) (start : Nat) : Cls :=
  fun q c => start ≤ q ∧ Admitted rows c

theorem Trapped.leg {A rows} (h : Trapped A rows rows) (start deadline : Nat)
    (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false) :
    Leg S deadline (Stay rows start) fun q c => start+1 ≤ q ∧ A c := by
  apply Leg.of_inv (Stay rows start)
  · exact fun _ _ x => x
  · exact fun _ c _ x => (h S out c x.2).1
  · rintro k c n d _ ⟨le,z⟩ t _
    have cost := t.pos
    rcases (h S out c z).2 _ _ t with m | a
    · exact .inl ⟨by omega,m⟩
    · exact .inr ⟨by omega,a⟩

#print axioms trapped_of_check
#print axioms trapped_of_closes
#print axioms Trapped.leg
end Smb.Bound.Sweep
