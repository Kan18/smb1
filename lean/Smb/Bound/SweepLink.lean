import Smb.Bound.SweepHandler
import Smb.Bound.SweepCold

/-!
# The first accepted cold Start, the actual load and the first screen successor

The physical machine may use *any* device on any transition. The criterion
for a cold acceptance is mode 1 after the first post-boot handler. No
particular controller byte, observed trace or duration is assumed.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Hardware Smb.Level.Pipe
variable {δ : Type} [Device δ]

structure Known (s : Node) (c : Plan.Core) : Prop where
  cart_ok : Code cart c.p
  fit : Fits s c.p
  aligned : Aligned c

/-- No overflow assumption needed for this part of the path. -/
def Secure (c : Plan.Core) : Prop :=
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, t.Inside k →
    (Plan.Mach.run k t).p.bad = false ∧ pipeSpec.out (Plan.Mach.run k t).p.ram = false ∧
    RegPc δ t k

/-- A checked set of physical return masks. In particular the status-register
stack copy and the RAM passed to the next handler remain in this assertion. -/
def Received (p : Mark → Bool) (c : Plan.Core) : Prop :=
  ∃ m, p m = true ∧ Known (resumes m) c

def To (c : Plan.Core) (p : Mark → Bool) (paid : Bool) : Prop :=
  Secure c ∧
  ∀ (δ : Type) [Device δ] (t : Plan.Mach δ), t.core = c → ∀ k, t.Done k →
    (paid = true → t.Clears k) ∧ Received p (enterCore (Plan.Mach.run k t).core)

theorem checks_parts {s : Node} {p : Mark → Bool} (h : checks s p = true) :
    Check s budget ∧ ∀ m ∈ results s budget, p m = true := by
  simp only [checks,passes,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨Bool.and_eq_true_iff.mpr ⟨h.1,List.all_eq_true.mpr fun m hm => (h.2 m hm).1⟩,
    fun m hm => (h.2 m hm).2⟩

theorem ensures {s : Node} {c : Plan.Core} {p : Mark → Bool} {paid : Bool}
    (h : checks s p = true) (hc : Known s c)
    (price : ∀ m, p m = true → paid = true → m.seen = true) : To c p paid := by
  obtain ⟨check,post⟩ := checks_parts h
  constructor
  · intro δ _ t eq k inside
    subst c
    obtain ⟨bad,q,reg,_⟩ := handler check t hc.cart_ok hc.fit k inside
    exact ⟨bad,q,reg⟩
  · intro δ _ t eq k done
    subst c
    obtain ⟨_,_,_,ret⟩ := handler check t hc.cart_ok hc.fit k done.1
    obtain ⟨m,r⟩ := ret done.2
    have z := post m r.mem
    exact ⟨fun e => r.price (price m z e),m,z,r.code,r.fit,r.aligned⟩

structure State (c : Plan.Core) (task screen clock : UInt8) : Prop where
  mode : c.p.ram 0x770 = 1
  task_eq : c.p.ram 0x772 = task
  screen_eq : c.p.ram 0x73C = screen
  clock_eq : c.p.ram 0x77F = clock
  world : c.p.ram 0x75F = 0
  level : c.p.ram 0x75C = 0
  pause : c.p.ram 0x776 = 0

theorem state_of_stage {m : Mark} {c : Plan.Core} {a b d : UInt8}
    (h : Known (resumes m) c) (st : stage m a b d = true) : State c a b d := by
  simp only [stage,Bool.and_eq_true] at st
  obtain ⟨⟨⟨⟨⟨⟨mode,task⟩,screen⟩,clock⟩,world⟩,level⟩,pause⟩ := st
  exact ⟨h.fit.byte mode,h.fit.byte task,h.fit.byte screen,h.fit.byte clock,
    h.fit.byte world,h.fit.byte level,h.fit.byte pause⟩

/-- Mode selection itself. Quantifies over all clean *and unclean* prefixes. -/
theorem first {c : Plan.Core} (start : Boot.Start c) : To c afterStart false := by
  obtain ⟨code,fit⟩ := start_covers start
  exact ensures cold_checked ⟨code,fit,boot_aligned start⟩ (by simp)

/-- The following action, not the mode-change handler, really clears RAM. -/
theorem load {c : Plan.Core} (r : Received afterStart c) (accepted : c.p.ram 0x770 = 1) :
    State c 0 14 15 ∧ To c afterArea true := by
  obtain ⟨m,z,known⟩ := r
  simp only [afterStart,Bool.or_eq_true,Bool.and_eq_true] at z
  rcases z with impossible | ⟨stage,check⟩
  · exact (known.fit.ne impossible accepted).elim
  · refine ⟨state_of_stage known stage,ensures check known ?_⟩
    intro m h _
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem screen {c : Plan.Core} (r : Received afterArea c) :
    State c 1 0 14 ∧ To c afterScreen false := by
  obtain ⟨m,z,known⟩ := r
  simp only [afterArea,Bool.and_eq_true] at z
  exact ⟨state_of_stage known z.1.2,ensures z.2 known (by simp)⟩

theorem successor {c : Plan.Core} (r : Received afterScreen c) : State c 1 1 13 := by
  obtain ⟨m,z,known⟩ := r
  exact state_of_stage known z

/-- The interface exported to the next script proof. -/
theorem cold_physical :
    (∀ c, Boot.Start c → To c afterStart false) ∧
    (∀ c, Received afterStart c → c.p.ram 0x770 = 1 → State c 0 14 15 ∧ To c afterArea true) ∧
    (∀ c, Received afterArea c → State c 1 0 14 ∧ To c afterScreen false) ∧
    (∀ c, Received afterScreen c → State c 1 1 13) :=
  ⟨fun _ => first,fun _ => load,fun _ => screen,fun _ => successor⟩

#print axioms cold_physical
end Smb.Bound.Sweep
