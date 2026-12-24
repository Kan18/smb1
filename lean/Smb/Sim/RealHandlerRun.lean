import Smb.Sim.RealHandlerTail
import Smb.Sim.RunC

/-! Join the first five instructions, the staged body and the RTI tail.
All bounds refer to the original handler entry, including short clean prefixes. -/
namespace Smb.Sim.RealHandler
open Smb.Plan Smb.Hardware Smb.Model.Play
variable {δ : Type} [Device δ]

/-- Exactly the observations the composition consumes from the real prologue. -/
structure Prefix (t : Mach δ) (P : Plan.Core → Prop) : Prop where
  safe : ∀ j ≤ 5, (Mach.run j t).p.bad = false
  steps : ∀ j < 5, Instruction t j
  before : ∀ j < 5, pcAt t j ≠ 0x8178 ∧ pcAt t j ≠ idlePC
  post : P (Mach.run 5 t).core

/-- A clean prefix ending before or at the first tail visit. -/
private theorem before_tail {P Q : Plan.Core → Prop} {V : List UInt16} {t : Mach δ}
    (pre : Prefix t P) (body : RunC P V 0x8178 Q) (k : Nat)
    (avoid : ∀ j < k, pcAt t j ≠ 0x8178) (clean : t.Clean k) :
    (Mach.run k t).p.bad = false ∧ (∀ j < k, Instruction t j) ∧
    (∀ j, 5 ≤ j → j < k → nmiOn t (j+1) = false) ∧
    (pcAt t k = 0x8178 → Q (Mach.run k t).core) := by
  rcases Nat.lt_or_ge k 5 with h|h
  · exact ⟨pre.safe k (by omega), fun j hj => pre.steps j (by omega),
      fun _ _ hj => by omega, fun hit => ((pre.before k h).1 hit).elim⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨safe,good,_,post⟩ := body δ (Mach.run 5 t) pre.post n
    (fun j hj => by rw [← pcAt_add]; exact avoid _ (by omega))
    (fun j hj => by rw [← Smb.Mach.mach_run_add]; exact clean _ (by omega))
  refine ⟨by rw [Smb.Mach.mach_run_add]; exact safe, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.lt_or_ge j 5 with hl|hr
    · exact pre.steps j hl
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨h₀,h₁,h₂,_⟩ := good d (by omega)
    exact (Instruction.shift t 5 d).1 ⟨h₀,h₁,h₂⟩
  · intro j hj hlt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ((good_add t 5 d).2 (good d (by omega))).2.2.2
  · rw [pcAt_add, Smb.Mach.mach_run_add]; exact post

/-- A first tail visit before idle, reached on a clean prefix. -/
structure TailVisit (t : Mach δ) (m : Nat) : Prop where
  inside : t.Inside m
  clean : t.Clean m
  first : ∀ j < m, pcAt t j ≠ 0x8178
  hit : pcAt t m = 0x8178

/-- Every clean inside prefix satisfies the hardware regularity contract, even
if the body waits on its device forever. On reaching the tail its five
instructions determine the first idle PC. -/
theorem regular {P Q : Plan.Core → Prop} {V : List UInt16} {t : Mach δ}
    (pre : Prefix t P) (body : RunC P V 0x8178 Q)
    (tail : ∀ m, TailVisit t m → Q (Mach.run m t).core →
      Slice.TailPre (Mach.run m t) ∧ Smb.Abs.Code romB (Mach.run m t).p)
    (k : Nat) (inside : t.Inside k) (clean : t.Clean k) :
    (Mach.run k t).p.bad = false ∧ RegPc δ t k := by
  classical
  by_cases hit : ∃ m ≤ k, pcAt t m = 0x8178
  · obtain ⟨m,hm,pc,first⟩ := Slice.first_hit k hit
    obtain ⟨_,before,off,post⟩ := before_tail pre body m first (fun j hj => clean j (by omega))
    obtain ⟨ht,hc⟩ := tail m ⟨fun j hj => inside j (by omega),fun j hj => clean j (by omega),first,pc⟩ (post pc)
    obtain ⟨steps,safe,ret⟩ := tail_instructions _ ht hc
    have ret' : pcAt t (m+5) = idlePC := by rw [pcAt_add]; exact ret
    have bound : k ≤ m+5 := by
      apply Nat.le_of_not_lt
      intro h
      exact inside _ h ret'
    have instr (j : Nat) (hj : j < k) : Instruction t j := by
      rcases Nat.lt_or_ge j m with h|h
      · exact before j h
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      exact (Instruction.shift t m d).1 (steps d (by omega)).1
    refine ⟨?_,⟨⟨?_,?_,fun j hj => (instr j hj).noRmw⟩,fun j hj => (instr j hj).rom⟩⟩
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Smb.Mach.mach_run_add]; exact safe d (by omega)
    · intro j h5 hj he
      rcases Nat.lt_or_ge j m with h|h
      · exact Bool.noConfusion ((off j h5 h).symm.trans he.2)
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
      have localEn : Enables (Mach.run m t) d := by
        simpa only [Enables,nmiOn,Nat.add_assoc,← Smb.Mach.mach_run_add] using he
      obtain rfl := (steps d (by omega)).2 localEn
      exact ⟨by omega, by simpa using pc, fun _ => ret'⟩
    · intro i j hij hj clear _
      exact ((instr i (by omega)).noClear clear.1).elim
  · have omitTail : ∀ j < k, pcAt t j ≠ 0x8178 := fun j hj eq => hit ⟨j,by omega,eq⟩
    obtain ⟨safe,instr,off,_⟩ := before_tail pre body k omitTail clean
    exact ⟨safe,⟨⟨fun j h5 hj he => Bool.noConfusion ((off j h5 hj).symm.trans he.2),
      fun i _ hij hj h _ => ((instr i (by omega)).noClear h.1).elim,
      fun j hj => (instr j hj).noRmw⟩,fun j hj => (instr j hj).rom⟩⟩

/-- From the first visit to the tail, obtain the actual return length and its
outcome for the hardware handoff. This does not require body termination. -/
theorem completed {P Q : Plan.Core → Prop} {V : List UInt16} {t : Mach δ}
    (pre : Prefix t P) (body : RunC P V 0x8178 Q)
    (m : Nat) (inside : t.Inside m) (clean : t.Clean m)
    (first : ∀ j < m, pcAt t j ≠ 0x8178) (hit : pcAt t m = 0x8178)
    {R : Plan.Core → Prop}
    (close : ∀ m, TailVisit t m → Q (Mach.run m t).core →
      (Mach.run m t).Done 5 ∧ R (enterCore (Mach.run 5 (Mach.run m t)).core)) :
    t.Done (m+5) ∧ R (enterCore (Mach.run (m+5) t).core) := by
  have h := (before_tail pre body m first clean).2.2.2 hit
  obtain ⟨⟨di,de⟩,out⟩ := close m ⟨inside,clean,first,hit⟩ h
  refine ⟨⟨?_,by rw [Smb.Mach.mach_run_add]; exact de⟩,by rw [Smb.Mach.mach_run_add]; exact out⟩
  intro j hj
  rcases Nat.lt_or_ge j m with h|h
  · exact inside j h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Smb.Mach.mach_run_add]; exact di d (by omega)

/-- An enabled return must have gone through the staged tail. The body
contract permits an off-tail visit to idle only while NMIs are disabled. -/
theorem completed_on {P Q : Plan.Core → Prop} {V : List UInt16} {t : Mach δ}
    (pre : Prefix t P) (body : RunC P V 0x8178 Q)
    (off5 : nmiOn t 5 = false)
    (k : Nat) (done : t.Done k) (clean : t.Clean k) (onRet : nmiOn t k = true)
    {R : Plan.Core → Prop}
    (close : ∀ m, TailVisit t m → Q (Mach.run m t).core →
      (Mach.run m t).Done 5 ∧ R (enterCore (Mach.run 5 (Mach.run m t)).core)) :
    R (enterCore (Mach.run k t).core) := by
  classical
  by_cases h : ∃ m ≤ k, pcAt t m = 0x8178
  · obtain ⟨m,hm,hit,first⟩ := Slice.first_hit k h
    obtain ⟨other,out⟩ := completed pre body m (fun j hj => done.1 j (by omega))
      (fun j hj => clean j (by omega)) first hit close
    have eq : k = m+5 := by
      rcases Nat.lt_trichotomy k (m+5) with lt|eq|gt
      · exact (other.1 k lt done.2).elim
      · exact eq
      · exact (done.1 _ gt other.2).elim
    rw [eq]; exact out
  · by_cases short : k < 5
    · exact ((pre.before k short).2 done.2).elim
    have off := (before_tail pre body k (fun j hj x => h ⟨j,by omega,x⟩) clean).2.2.1
    have disabled : nmiOn t k = false := by
      cases k with
      | zero => omega
      | succ j =>
        by_cases hj : 5 ≤ j
        · exact off j hj (by omega)
        · have : j+1 = 5 := by omega
          rw [this]; exact off5
    exact Bool.noConfusion (disabled.symm.trans onRet)

end Smb.Sim.RealHandler
