import Smb.Bound.SweepHandler
import Smb.Bound.SweepSeal
import Smb.Hardware.Final

/-!
# A clocked, checked lower bound from frontier certificates

An invariant over actual physical states at each handler charge. The policy
never has to establish progress: an infinite wait loop is a safe outcome.
Irrespective of guesses or keys, every widening must first pass inclusion.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

def Covered (l : List Node) (p : Plain) := ∃ s ∈ l, Fits s p

theorem reduce_sound {l : List Node} {p : Plain} (ks : Keys) (h : Covered l p) :
    Covered (reduce ks l) p := by
  unfold reduce
  dsimp only
  split
  · rename_i sub
    obtain ⟨a,ha,hf⟩ := h
    obtain ⟨b,hb,sb⟩ := List.any_eq_true.mp (List.all_eq_true.mp sub _ ha)
    exact ⟨b,hb,hf.mono sb⟩
  · exact h

theorem after_succ (q : Policy) (n : Nat) (w : Layer) :
    w.after q (n+1) = ((w.after q n).result q).2 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [Layer.after,ih]; rfl

theorem accepts {q : Policy} {n : Nat} {w : Layer} (h : w.cert q n = true) :
    ∀ j, j < n → ((w.after q j).result q).1 = true := by
  induction n generalizing w with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [Layer.cert] at h
    obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => exact here
    | succ j => exact ih later j (by omega)

theorem layer_checkWith {ord : Order} {fuel} {ks : Keys} {w : Layer}
    (h : (w.result (profile ord fuel ks)).1 = true) {s : Node} (hs : s ∈ w.ready) : Check s fuel ord := by
  have mem : run (ordered ord) fuel s ∈ w.executions (profile ord fuel ks) := List.mem_map.mpr ⟨s,hs,rfl⟩
  have all : ((w.executions (profile ord fuel ks)).all fun u => u.todo.isEmpty && u.ends.all back) = true := h
  exact List.all_eq_true.mp all _ mem

theorem layer_check {fuel} {ks : Keys} {w : Layer}
    (h : (w.result (policy fuel ks)).1 = true) {s : Node} (hs : s ∈ w.ready) : Check s fuel :=
  layer_checkWith (ord := pins) (ks := ks) h hs

theorem carry (q : Policy) (w : Layer) {p : Plain} (h : Covered w.later p) :
    Covered (w.result q).2.ready p := by
  apply reduce_sound
  obtain ⟨a,b,c⟩ := h
  exact ⟨a,List.mem_append_left _ b,c⟩

theorem layer_crossWith {ord : Order} {fuel : Nat} {ks : Keys} {w : Layer} {s : Node} (hs : s ∈ w.ready)
    {δ : Type} [Device δ] {t : Plan.Mach δ} {k : Nat} {m : Mark} (r : Return s fuel t k m ord) :
    let q := profile ord fuel ks
    let next := (w.result q).2
    let p := (enterCore (Plan.Mach.run k t).core).p
    Covered next.ready p ∨ (t.Clears k ∧ Covered next.later p) := by
  let q := profile ord fuel ks
  have mem : run (ordered ord) fuel s ∈ w.executions q := List.mem_map.mpr ⟨s,hs,rfl⟩
  have out : m ∈ (w.executions q).flatMap Work.ends := List.mem_flatMap.mpr ⟨_,mem,r.mem⟩
  cases seen : m.seen with
  | false =>
    left
    apply reduce_sound
    exact ⟨q.restart m,List.mem_append_right _ (List.mem_map.mpr
      ⟨m,List.mem_filter.mpr ⟨out,by simp [seen]⟩,rfl⟩),r.fit⟩
  | true =>
    right
    refine ⟨r.price seen,?_⟩
    apply reduce_sound
    exact ⟨q.restart m,List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨out,seen⟩,rfl⟩,r.fit⟩

theorem layer_cross {fuel : Nat} {ks : Keys} {w : Layer} {s : Node} (hs : s ∈ w.ready)
    {δ : Type} [Device δ] {t : Plan.Mach δ} {k : Nat} {m : Mark} (r : Return s fuel t k m) :
    let q := policy fuel ks
    let next := (w.result q).2
    let p := (enterCore (Plan.Mach.run k t).core).p
    Covered next.ready p ∨ (t.Clears k ∧ Covered next.later p) :=
  layer_crossWith (ord := pins) (ks := ks) hs r

theorem layer_next {fuel : Nat} {ks : Keys} {w : Layer} {s : Node} (hs : s ∈ w.ready)
    {δ : Type} [Device δ] {t : Plan.Mach δ} {k : Nat} {m : Mark} (r : Return s fuel t k m) :
    let q := policy fuel ks
    let next := (w.result q).2
    let p := (enterCore (Plan.Mach.run k t).core).p
    Covered next.ready p ∨ (t.Clears k ∧ Covered (next.result q).2.ready p) := by
  rcases layer_cross (ks := ks) hs r with now | ⟨paid,delay⟩
  · exact .inl now
  · exact .inr ⟨paid,carry _ _ delay⟩

def Frontier (q : Policy) (T j : Nat) (c : Plan.Core) : Prop :=
  T ≤ j ∨ (Code cart c.p ∧ Covered (initialLayer.after q j).ready c.p)

theorem of_cert_for (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    {fuel T : Nat} {ks : Keys} (h : initialLayer.cert (policy fuel ks) T = true) :
    S.Bound (32 + T + 1) := by
  let q := policy fuel ks
  apply Hardware.timed S (Frontier q T) T
  · intro c start
    obtain ⟨code,fit⟩ := start_covers start
    exact .inr ⟨code,cold,.head _,fit⟩
  · intro j t hj inv k inside _
    obtain ⟨code,s,hs,fit⟩ := inv.resolve_left (Nat.not_le.mpr hj)
    have check := layer_check (accepts h j hj) hs
    obtain ⟨safe,quiet,reg,_⟩ := handler check t code fit k inside
    exact ⟨safe,reg,out _ quiet⟩
  · intro j t hj inv k done _
    obtain ⟨code,s,hs,fit⟩ := inv.resolve_left (Nat.not_le.mpr hj)
    have check := layer_check (accepts h j hj) hs
    obtain ⟨_,_,_,fin⟩ := handler check t code fit k done.1
    obtain ⟨m,r⟩ := fin done.2
    rcases layer_next (ks := ks) hs r with first | ⟨paid,second⟩
    · refine ⟨j+1,.inl (by omega),.inr ⟨r.code,?_⟩⟩
      rw [after_succ];exact first
    · refine ⟨j+2,.inr ⟨by omega,paid⟩,.inr ⟨r.code,?_⟩⟩
      rw [after_succ,after_succ];exact second

theorem of_cert {fuel T : Nat} {ks : Keys} (h : initialLayer.cert (policy fuel ks) T = true) :
    pipeSpec.Bound (32 + T + 1) :=
  of_cert_for pipeSpec (fun _ h => h) h

/-- The startup scans check every prefix; they do not prune overflowing
states. Before this horizon we may therefore discard NoOverflow entirely. -/
def every : Spec := {pipeSpec with ok := fun _ => true, ok_congr := fun _ _ _ => rfl}

theorem every_go (n : Nat) (s : NES) : every.goClean n s = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have always (u : NES) : every.okN u = true := rfl
    simp [Spec.goClean,always,ih]

theorem every_run (l : List UInt8) (s : NES) : every.runClean l s = true := by
  have always (u : NES) : every.okN u = true := rfl
  induction l generalizing s with
  | nil => rfl
  | cons b l ih => simp [Spec.runClean,always,every_go,ih]

theorem regardless {fuel T : Nat} {ks : Keys} (h : initialLayer.cert (policy fuel ks) T = true)
    (l : List UInt8) (short : l.length < 32 + T + 1) :
    pipeSpec.outN (NES.runFrames l initial) = false ∧ cpuFault l = false :=
  of_cert_for every (fun _ h => h) h l short (every_run l initial)

#print axioms of_cert
#print axioms regardless
end Smb.Bound.Sweep
