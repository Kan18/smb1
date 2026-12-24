import Smb.Hardware.Lemmas
import Smb.Hardware.Statement
import Smb.Level.Spec

/-!
# The invariant of the induction over the NES run

The run is followed one instruction at a time from the first handler entry of frame 32. A
configuration is the frame index `m`, the instruction budget `fuel` left in the frame, and the
observed NES `o` (`Smb.Hardware.Glob`). `Inv` holds at every configuration:

* `Gl`: the rest of the run from here ends in the final state (`wl` of it is fixed, so read logs
  are prefixes of the final log `Λ`); the state is reachable; the budget cannot run out; and the
  no-overflow assumption holds from here on.
* `G q c`: the caller's invariant at the current run's entry state `c`, with `q` frames charged
  since frame 32, and `32 + q` at most the entry's frame.
* `Phase`: where the current run is, with the `Mach Tape` state it is
  related to and the timing facts the frame counts need.
-/
namespace Smb.Hardware.Inv
open Smb Smb.Plan Smb.Goal Smb.Level TapeSim Lem Glob

variable (S : Spec)

/-- The frame index, counting a state at which the frame has ended as being in the next frame. -/
def meff (m : Nat) (s : NES) : Nat := m + (if s.frameDone then 1 else 0)

/-- `Reg`'s cycle counts between instructions up to `j` are at most `E`. -/
def CycInv (t : Mach Tape) (j E : Nat) : Prop := ∀ i i', i ≤ i' → i' ≤ j → cycles t i i' ≤ E

/-- A prefix of `j` instructions of the run from `t`, followed by the NES up to `o`. -/
structure Live (Λ : List UInt8) (t : Mach Tape) (j : Nat) (o : Obs) : Prop where
  rel : Lem.Rel Λ o (Mach.run j t)
  inside : t.Inside j
  clean : S.Clean t j
  bad : (Mach.run j t).p.bad = false
  hij : o.hij = false

/-- The NES clock since the entry: entry position `e`, `E` NES cycles, `w` frame ends whose
lengths add up to `L`. -/
structure Clock (fc e E w L m : Nat) (s : NES) : Prop where
  e_lo : 342 ≤ e
  sum : fp s + L = e + 3 * E
  lsum : L ≤ 89342 * w
  frame : meff m s = fc + w

/-- After the tail's read: no entry before frame `R`, which is at least the frame after the
entry's. -/
structure WaitR (fc R m : Nat) (s : NES) : Prop where
  lo : fc + 1 ≤ R
  hi : R ≤ meff m s + 1
  inv : meff m s < R → 342 ≤ fp s ∧ s.vbl = false ∧ s.nmiPending = false

/-- The run has returned after `k` instructions; the NES spins in the idle loop. -/
structure Fixed (t : Mach Tape) (k : Nat) (o : Obs) : Prop where
  done : t.Done k
  clean : S.Clean t k
  bad : (Mach.run k t).p.bad = false
  iflag : (Mach.run k t).p.regs.p &&& CPU.FI ≠ 0
  rel : TRel o (Mach.run k t)
  hij : o.hij = false

/-- Where the current run (entered from `t` in frame `fc`) is. -/
inductive Phase (Λ : List UInt8) (t : Mach Tape) (fc m : Nat) (o : Obs) : Prop
  | pro (i e E w L : Nat) : i < 5 → ProOk i o.w.nes → Live S Λ t i o → Clock fc e E w L m o.w.nes →
      CycInv t i E → (∀ i', i' < i → pcAt t i' ≠ 0x8178) → Phase Λ t fc m o
  | body (j e E w L : Nat) : 5 ≤ j → BodyOk o.w.nes → o.w.nes.pc ≠ idlePC → Live S Λ t j o →
      Clock fc e E w L m o.w.nes → CycInv t j E → (∀ i, i < j → pcAt t i ≠ 0x8178) → Phase Λ t fc m o
  | wait (p jr R Er : Nat) : p ≤ 3 → 5 ≤ jr → WaitF p o.w.nes → o.w.nes.pc = waitPC p →
      Live S Λ t (jr + 1 + p) o → WaitR fc R m o.w.nes → CycInv t jr Er → (clearCost ≤ Er → fc + 2 ≤ R) →
      (∀ i, jr ≤ i → i ≤ jr + 1 + p → pcAt t i ≠ 0x90CC) → (p = 3 → Enables t (jr + 3)) →
      Phase Λ t fc m o
  | idle (k R : Nat) : Fixed S t k o → WaitF 4 o.w.nes → o.w.nes.pc = idlePC → WaitR fc R m o.w.nes →
      (t.Clears k → fc + 2 ≤ R) → Phase Λ t fc m o
  | dead (k : Nat) : Fixed S t k o → BodyOk o.w.nes → o.w.nes.pc = idlePC → Phase Λ t fc m o

/-! ## The global part -/

/-- What remains of the run from a configuration. -/
def finO (inputs : List UInt8) (m fuel : Nat) (o : Obs) : Obs := runO (inputs.drop (m + 1)) (goO fuel o)

structure Gl (inputs Λ : List UInt8) (FW : Watch) (m fuel : Nat) (o : Obs) : Prop where
  fin : wl (finO inputs m fuel o) = ⟨FW, Λ⟩
  lo : 32 ≤ m
  hi : m < inputs.length
  reach : Reach o.w.nes
  fuel1 : 1 ≤ fuel
  fuelOk : o.w.nes.frameDone = false → 6 * NES.frameFuel ≤ fp o.w.nes + 6 * fuel
  cleanNow : S.okN o.w.nes = true
  cleanGo : S.goClean fuel o.w.nes = true
  cleanRest : S.runClean (inputs.drop (m + 1)) (NES.frame.go fuel o.w.nes) = true

/-- The run part of the invariant. -/
def PI (G : Nat → Plan.Core → Prop) (Λ : List UInt8) (m : Nat) (o : Obs) : Prop :=
  ∃ q t fc, G q t.core ∧ 32 + q ≤ fc ∧ fc ≤ m ∧ Phase S Λ t fc m o

/-- **The invariant.** -/
def Inv (G : Nat → Plan.Core → Prop) (inputs Λ : List UInt8) (FW : Watch) (m fuel : Nat) (o : Obs) : Prop :=
  Gl S inputs Λ FW m fuel o ∧ PI S G Λ m o

variable {S : Spec}

/-! ## One instruction, globally -/

theorem log_prefix {inputs Λ : List UInt8} {FW : Watch} {m fuel : Nat} {o : Obs}
    (h : wl (finO inputs m fuel o) = ⟨FW, Λ⟩) : o.log <+: Λ := by
  obtain ⟨l₁, h₁⟩ := goO_log fuel o
  obtain ⟨l₂, h₂⟩ := runO_log (inputs.drop (m + 1)) (goO fuel o)
  have e : (finO inputs m fuel o).log = Λ := congrArg WL.log h
  unfold finO at e
  rw [h₂, h₁] at e
  exact ⟨l₁ ++ l₂, by rw [← e, List.append_assoc]⟩

theorem nes_ostep (o : Obs) : (ostep o).w.nes = (CPU.step.run o.w.nes).2 := nes_step o

/-- What one instruction does to the global part. -/
theorem gl_step {inputs Λ : List UInt8} {FW : Watch} {m fuel : Nat} {o : Obs} (H : Hyps)
    (hg : Gl S inputs Λ FW m fuel o) (hnd : o.w.nes.frameDone = false) :
    ∃ f', fuel = f' + 1 ∧ Gl S inputs Λ FW m f' (ostep o) ∧ (ostep o).log <+: Λ ∧
      S.okN (CPU.step.run o.w.nes).2 = true := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by have := hg.fuel1; omega⟩
  have hc := H.clock o.w.nes hg.reach hnd
  simp only at hc
  obtain ⟨hlt, hl1, hl2, hD1, hD2, hnw, hw⟩ := hc
  have hfu := hg.fuelOk hnd
  have hgo : S.goClean (f' + 1) o.w.nes = true := hg.cleanGo
  simp only [Spec.goClean, hnd, Bool.false_or, Bool.and_eq_true] at hgo
  have hfin : wl (finO inputs m f' (ostep o)) = ⟨FW, Λ⟩ := by
    rw [← hg.fin]; unfold finO; simp only [goO, hnd, Bool.false_eq_true, ↓reduceIte]
  have e := nes_ostep o
  have hFF : NES.frameFuel = 100000 := rfl
  refine ⟨f', rfl, ⟨hfin, hg.lo, hg.hi, ?_, ?_, ?_, ?_, ?_, ?_⟩, log_prefix hfin, hgo.1⟩
  · rw [e]; exact Reach.step _ hg.reach hnd
  · omega
  · intro h; rw [e] at h ⊢; have := hnw h; omega
  · rw [e]; exact hgo.1
  · rw [e]; exact hgo.2
  · have h := hg.cleanRest
    rw [e]
    simpa only [NES.frame.go, hnd, Bool.false_eq_true, ↓reduceIte] using h

/-- A frame boundary. -/
theorem gl_frame {inputs Λ : List UInt8} {FW : Watch} {m fuel : Nat} {o : Obs}
    (hg : Gl S inputs Λ FW m fuel o) (hd : o.w.nes.frameDone = true) (hm : m + 1 < inputs.length) :
    Gl S inputs Λ FW (m + 1) NES.frameFuel (startO inputs[m + 1] o) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by have := hg.fuel1; omega⟩
  have hdrop : inputs.drop (m + 1) = inputs[m + 1] :: inputs.drop (m + 1 + 1) := List.drop_eq_getElem_cons hm
  have hgo : NES.frame.go (f' + 1) o.w.nes = o.w.nes := by simp [NES.frame.go, hd]
  have hr := hg.cleanRest
  rw [hgo, hdrop] at hr
  simp only [Spec.runClean, Bool.and_eq_true] at hr
  obtain ⟨⟨_, hr2⟩, hr3⟩ := hr
  refine ⟨?_, by have := hg.lo; omega, hm, Reach.start _ _ hg.reach, by decide, fun _ => by omega,
    hg.cleanNow, hr2, hr3⟩
  rw [← hg.fin]
  unfold finO
  rw [hdrop]
  simp only [goO, hd, ↓reduceIte]
  rfl

/-- The end of the last frame: the configuration is the final state. -/
theorem gl_end {inputs Λ : List UInt8} {FW : Watch} {m fuel : Nat} {o : Obs}
    (hg : Gl S inputs Λ FW m fuel o) (hd : o.w.nes.frameDone = true) (hm : m + 1 = inputs.length) :
    o.w = FW := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by have := hg.fuel1; omega⟩
  have h := hg.fin
  unfold finO at h
  rw [List.drop_eq_nil_of_le (by omega)] at h
  simp only [goO, hd, ↓reduceIte] at h
  exact congrArg WL.w h

/-! ## The observed step -/

theorem ostep_nopoll (o : Obs) (h : Bus.nmiPolled (stepQ.run o).2 = false) : ostep o = (stepQ.run o).2 := by
  unfold ostep; rw [obs_step_split, h]; rfl

theorem ostep_poll (o : Obs) (h : Bus.nmiPolled (stepQ.run o).2 = true) :
    ostep o = { (CPU.nmi.run (stepQ.run o).2).2 with hij := false } := by
  unfold ostep; rw [obs_step_split, h]; rfl

theorem nes_nopoll (o : Obs) (h : Bus.nmiPolled (stepQ.run o).2 = false) :
    (CPU.step.run o.w.nes).2 = (stepQ.run o).2.w.nes := by
  rw [← nes_ostep, ostep_nopoll o h]

theorem nes_poll (o : Obs) (h : Bus.nmiPolled (stepQ.run o).2 = true) :
    (CPU.step.run o.w.nes).2 = (CPU.nmi.run (stepQ.run o).2).2.w.nes := by
  rw [← nes_ostep, ostep_poll o h]

theorem log_q (o : Obs) (h : (ostep o).log <+: Λ) : (stepQ.run o).2.log <+: Λ := by
  by_cases hp : Bus.nmiPolled (stepQ.run o).2 = true
  · rw [ostep_poll o hp] at h
    obtain ⟨l, hl⟩ := TapeSim.nmi.1 (stepQ.run o).2
    exact List.IsPrefix.trans ⟨l, hl.symm⟩ h
  · rw [ostep_nopoll o (by simpa using hp)] at h; exact h

theorem log_nmi (o : Obs) (hp : Bus.nmiPolled (stepQ.run o).2 = true) (h : (ostep o).log <+: Λ) :
    (CPU.nmi.run (stepQ.run o).2).2.log <+: Λ := by
  rw [ostep_poll o hp] at h; exact h

end Smb.Hardware.Inv
