import Smb.Mach.SimExec
import Smb.Plan.Interface

/-!
# The transfer lemma: a `Plain` run that is not `bad` is a `Mach δ` run

`step_p`: if one `Plain` instruction from `t.p` does not go `bad`, the same instruction on `Mach δ` from `t`, for
any device, leaves the `Plain` component exactly where `Plain` leaves it. `run_p` is the same for `n` instructions,
so registers, RAM, ROM, cycle count and `bad = false` agree at every instruction boundary (`run_p_le`).

Nothing proved on `Plain` has to be proved again: a theorem about `Plain.run n s` with conclusion
`(Plain.run n s).bad = false` gives the same conclusion for `Mach.run n t` whenever `t.p = s`.

Also here: what `Mach.enter` does, and that it does not depend on the device (`enter_core`).
-/
namespace Smb.Mach
open Smb.Plan CPU

set_option linter.unusedSectionVars false
variable {δ : Type} [Device δ]

theorem msim_stepTail (op : UInt8) : MSim (CPU.stepTail (σ := Plan.Mach δ) op) (CPU.stepTail (σ := Plain) op) := by
  unfold CPU.stepTail
  refine MSim.bind (MSim.exec op) (fun _ => ?_)
  msim_tac

theorem msim_step : MSim (CPU.step (σ := Plan.Mach δ)) (CPU.step (σ := Plain)) := by
  unfold CPU.step
  refine MSim.bind ?_ msim_stepTail
  msim_tac

/-- `bad` is sticky on `Plain`: a step that ends not `bad` started not `bad`. -/
theorem plain_bad_of_step {u : Plain} (h : (CPU.step.run u).2.bad = false) : u.bad = false :=
  (msim_step (δ := Unit)).1 u h

theorem plain_bad_of_run : ∀ (n : Nat) {u : Plain}, (Plain.run n u).bad = false → u.bad = false
  | 0, _, h => h
  | n + 1, u, h => plain_bad_of_step (plain_bad_of_run n h)

/-- **One instruction.** -/
theorem step_p (t : Plan.Mach δ) (h : (CPU.step.run t.p).2.bad = false) :
    (CPU.step.run t).2.p = (CPU.step.run t.p).2 :=
  (msim_step.2 t h).2.1

/-- Such an instruction writes only RAM, so it leaves `ctrl` alone. -/
theorem step_ctrl (t : Plan.Mach δ) (h : (CPU.step.run t.p).2.bad = false) :
    (CPU.step.run t).2.ctrl = t.ctrl :=
  (msim_step.2 t h).2.2

/-- **The transfer lemma.** A `Plain` run of `n` instructions that is not `bad` at the end is, instruction for
instruction, the run of `Mach δ` from any state with that `Plain` component, for any device. -/
theorem run_p : ∀ (n : Nat) (t : Plan.Mach δ), (Plain.run n t.p).bad = false → (Plan.Mach.run n t).p = Plain.run n t.p
  | 0, _, _ => rfl
  | n + 1, t, h => by
    have h1 : (CPU.step.run t.p).2.bad = false := plain_bad_of_run n h
    have e := step_p t h1
    show (Plan.Mach.run n (CPU.step.run t).2).p = Plain.run n (CPU.step.run t.p).2
    have h' : (Plain.run n (CPU.step.run t).2.p).bad = false := by rw [e]; exact h
    rw [← e]
    exact run_p n _ h'

theorem plain_run_add : ∀ (m n : Nat) (u : Plain), Plain.run (m + n) u = Plain.run n (Plain.run m u)
  | 0, n, u => by simp [Plain.run]
  | m + 1, n, u => by
    rw [Nat.add_right_comm]
    exact plain_run_add m n (CPU.step.run u).2

theorem mach_run_add : ∀ (m n : Nat) (t : Plan.Mach δ), Plan.Mach.run (m + n) t = Plan.Mach.run n (Plan.Mach.run m t)
  | 0, n, t => by simp [Plan.Mach.run]
  | m + 1, n, t => by
    rw [Nat.add_right_comm]
    exact mach_run_add m n (CPU.step.run t).2

/-- Every intermediate state agrees too, and none is `bad`. -/
theorem run_p_le {n : Nat} (t : Plan.Mach δ) (h : (Plain.run n t.p).bad = false) {j : Nat} (hj : j ≤ n) :
    (Plan.Mach.run j t).p = Plain.run j t.p ∧ (Plan.Mach.run j t).p.bad = false := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [plain_run_add] at h
  have hj' := plain_bad_of_run d h
  exact ⟨run_p j t hj', by rw [run_p j t hj']; exact hj'⟩

/-! ## The NMI sequence -/

/-- `Mach.enter` does not depend on the device: the CPU side of the result is `enterCore` of the CPU side, for
every device. (The NMI sequence reads only the PC's page and the vector in ROM, and writes the stack.) -/
theorem enter_core (t : Plan.Mach δ) : (Plan.Mach.enter t).core = enterCore t.core := by
  simp only [Plan.Mach.enter, enterCore, Core.on, Plan.Mach.core, CPU.nmi, CPU.interrupt, CPU.dummyPc, CPU.push,
    CPU.getRegs, CPU.modRegs, CPU.rd, CPU.wr, CPU.nmiPending, CPU.clearNmiPending, bind, StateT.bind, StateT.run,
    pure, StateT.pure, Bus.read, Bus.write, Bus.regs, Bus.setRegs, Bus.nmiPending, Bus.clearNmiPending,
    Plan.Mach.read, Plan.Mach.write]
  rfl

end Smb.Mach
