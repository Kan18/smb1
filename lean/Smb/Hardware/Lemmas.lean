import Smb.Hardware.Glob
import Smb.Hardware.Enter

/-!
# Lemmas for the induction of `Smb.Hardware.Main`

* `Rel Λ o x`: the observed NES `o` and the tape machine `x` are related, and `x`'s tape is
  what remains of the run's whole log `Λ` after `o`'s log. `adv`, `adv_nmi`: one instruction,
  the NMI sequence.
* `cycles_step`: `Reg`'s cycle count (modulo 2^64) grows by at most one instruction's count.
* `rmw_iff`: `RmwCtrl` on `Mach` is `RmwCtrlN` on the related NES.
* `enter_left`, `enter_clean`: the NMI sequence's pushes do not touch the bytes `leftRam` and
  `cleanRam` read.
* `idle_step`: the idle loop's `jmp $8057` changes nothing but the cycle count and the tape.
* `wl`: the observed NES without the hijack flag; `ostep` acts on it as `CPU.step` (`wl_ostep`).
-/
namespace Smb.Hardware.Lem
open Smb Smb.Plan Smb.Goal TapeSim

theorem run_succ' {δ : Type} [Device δ] (n : Nat) (t : Mach δ) :
    Mach.run (n + 1) t = (CPU.step.run (Mach.run n t)).2 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => show Mach.run (n + 1) (CPU.step.run t).2 = _; rw [ih]; rfl

theorem run_succQ (n : Nat) (t : Mach Tape) : Mach.run (n + 1) t = (stepQ.run (Mach.run n t)).2 := by
  rw [run_succ', mach_step]

/-! ## Cycle counts -/

theorem cyc_tri (a b c : UInt64) : (c - a).toNat ≤ (c - b).toNat + (b - a).toNat := by
  rw [UInt64.toNat_sub, UInt64.toNat_sub, UInt64.toNat_sub]
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt
  simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at *
  omega

theorem cycles_step {δ : Type} [Device δ] (t : Mach δ) (i j : Nat) :
    cycles t i (j + 1) ≤ cycles t i j + ((Mach.run (j + 1) t).p.cyc - (Mach.run j t).p.cyc).toNat := by
  unfold cycles; have := cyc_tri ((Mach.run i t).p.cyc) ((Mach.run j t).p.cyc) ((Mach.run (j + 1) t).p.cyc); omega

theorem cycles_self {δ : Type} [Device δ] (t : Mach δ) (i : Nat) : cycles t i i = 0 := by
  simp [cycles]

/-! ## The relation with the tape -/

theorem drop_split {α : Type} {L l q Λ : List α} (h : q = L ++ l) (hp : q <+: Λ) :
    Λ.drop L.length = l ++ Λ.drop q.length := by
  obtain ⟨r, hr⟩ := hp
  subst hr; subst h
  simp [List.drop_append, List.append_assoc]

def Rel (Λ : List UInt8) (o : Obs) (x : Mach Tape) : Prop :=
  TRel o x ∧ x.dev.bytes = Λ.drop o.log.length

theorem adv {Λ : List UInt8} {o : Obs} {x : Mach Tape} (hR : Rel Λ o x)
    (hp : (stepQ.run o).2.log <+: Λ) (hh : (stepQ.run o).2.hij = false) :
    Rel Λ (stepQ.run o).2 (stepQ.run x).2 := by
  obtain ⟨l, hl⟩ := stepQ_sim.1 o
  have hd := drop_split hl hp
  obtain ⟨_, h1, h2, _⟩ := stepQ_sim.2.2 o x l (Λ.drop (stepQ.run o).2.log.length) hR.1 (fun _ => hh) hl
    (by rw [hR.2, hd])
  exact ⟨h1, h2⟩

theorem adv_nmi {Λ : List UInt8} {o : Obs} {x : Mach Tape} (hR : Rel Λ o x)
    (hp : (CPU.nmi.run o).2.log <+: Λ) : Rel Λ (CPU.nmi.run o).2 (CPU.nmi.run x).2 := by
  obtain ⟨l, hl⟩ := TapeSim.nmi.1 o
  have hd := drop_split hl hp
  obtain ⟨_, h1, h2, _⟩ := TapeSim.nmi.2.2 o x l (Λ.drop (CPU.nmi.run o).2.log.length) hR.1
    (fun h => by cases h) hl (by rw [hR.2, hd])
  exact ⟨h1, h2⟩

/-- `TRel` sees only registers, RAM, ROM, `ctrl` and `bad` of the machine. -/
theorem trel_congr {o : Obs} {x y : Mach Tape} (h : TRel o x) (h1 : y.p.regs = x.p.regs)
    (h2 : y.p.ram = x.p.ram) (h3 : y.p.prg = x.p.prg) (h4 : y.ctrl = x.ctrl) (h5 : y.p.bad = x.p.bad) :
    TRel o y :=
  { regs := h.regs.trans h1.symm
    ram := fun i => (h.ram i).trans (by rw [h2])
    size := h.size
    prg := fun a => (h.prg a).trans (by rw [h3])
    ctrl := h.ctrl.trans h4.symm
    dead := h.dead
    fault := fun e => h5 ▸ h.fault e
    dma := fun e1 e2 => h5 ▸ h.dma e1 e2 }

/-! ## `RmwCtrl` on both sides -/

theorem memN_eq {o : Obs} {t : Mach Tape} (hr : TRel o t) (a : UInt16) : memN o.w.nes a = memAt t a := by
  unfold memN memAt Plain.memRead Plain.inRam
  by_cases h : a < 0x2000
  · simp only [h, ↓reduceIte, decide_true, cond_true]; exact hr.ram a
  · simp only [h, ↓reduceIte, decide_false, cond_false]; exact hr.prg a

theorem rmw_iff {o : Obs} {t : Mach Tape} (j : Nat) (hr : TRel o (Mach.run j t)) :
    RmwCtrlN o.w.nes ↔ RmwCtrl t j := by
  have hpc : o.w.nes.pc = (Mach.run j t).p.regs.pc := congrArg Regs.pc hr.regs
  have hx : o.w.nes.x = (Mach.run j t).p.regs.x := congrArg Regs.x hr.regs
  unfold RmwCtrlN RmwCtrl
  simp only [memN_eq hr, hpc, hx]

/-! ## The NMI sequence keeps the bytes the goal reads -/

theorem stk_ne (x : UInt8) (i : UInt16)
    (hi : i = 0x300 ∨ i = 0x340 ∨ i = 0x770 ∨ i = 0x772 ∨ i = 0x75F ∨ i = 0x75C) :
    (i == (0x100 ||| x.toUInt16) &&& 0x7FF) = false := by
  rcases hi with h | h | h | h | h | h <;> subst h <;> simp only [beq_eq_false_iff_ne, ne_eq] <;> bv_decide

theorem enter_ram {δ : Type} [Device δ] (X : Mach δ) (i : UInt16)
    (hi : i = 0x300 ∨ i = 0x340 ∨ i = 0x770 ∨ i = 0x772 ∨ i = 0x75F ∨ i = 0x75C) :
    (Mach.enter X).p.ram i = X.p.ram i := by
  unfold Mach.enter
  simp only [CPU.nmi, CPU.interrupt, CPU.dummyPc, CPU.push]
  simp only [StateT.run, bind, StateT.bind, CPU.getRegs, CPU.modRegs, CPU.wr, CPU.rd, CPU.nmiPending,
    CPU.clearNmiPending, pure, StateT.pure, Bus.write, Bus.read, Bus.setRegs, Bus.regs, Mach.write, Mach.read,
    Bus.nmiPending, Bus.clearNmiPending, Id.run]
  simp only [stk_ne _ _ hi, Bool.and_false, cond_false]

theorem enter_left {δ : Type} [Device δ] (X : Mach δ) : leftRam (Mach.enter X).p.ram = leftRam X.p.ram := by
  unfold leftRam
  rw [enter_ram X 0x770 (by simp), enter_ram X 0x75F (by simp), enter_ram X 0x75C (by simp)]

theorem enter_clean {δ : Type} [Device δ] (X : Mach δ) : cleanRam (Mach.enter X).p.ram = cleanRam X.p.ram := by
  unfold cleanRam
  rw [enter_ram X 0x300 (by simp), enter_ram X 0x340 (by simp), enter_ram X 0x770 (by simp),
    enter_ram X 0x772 (by simp)]

/-- The NMI sequence's pushes stay in the stack page. -/
theorem enter_seen {δ : Type} [Device δ] (X : Mach δ) (i : UInt16) (hi : Smb.Level.Seen i) :
    (Mach.enter X).p.ram i = X.p.ram i := by
  have ne : ∀ x : UInt8, (i == (0x100 ||| x.toUInt16) &&& 0x7FF) = false := fun x => by
    obtain ⟨h1, h2⟩ := hi
    simp only [beq_eq_false_iff_ne, ne_eq]
    rcases h2 with h2 | h2 <;> bv_decide
  unfold Mach.enter
  simp only [CPU.nmi, CPU.interrupt, CPU.dummyPc, CPU.push]
  simp only [StateT.run, bind, StateT.bind, CPU.getRegs, CPU.modRegs, CPU.wr, CPU.rd, CPU.nmiPending,
    CPU.clearNmiPending, pure, StateT.pure, Bus.write, Bus.read, Bus.setRegs, Bus.regs, Mach.write, Mach.read,
    Bus.nmiPending, Bus.clearNmiPending, Id.run]
  simp only [ne, Bool.and_false, cond_false]

theorem enter_out (S : Smb.Level.Spec) {δ : Type} [Device δ] (X : Mach δ) :
    S.out (Mach.enter X).p.ram = S.out X.p.ram := S.out_congr _ _ (enter_seen X)

theorem enter_ok (S : Smb.Level.Spec) {δ : Type} [Device δ] (X : Mach δ) :
    S.ok (Mach.enter X).p.ram = S.ok X.p.ram := S.ok_congr _ _ (enter_seen X)

/-- The idle loop's bytes. -/
theorem prg57 : (prg.get! 0x57, prg.get! 0x58, prg.get! 0x59) = (0x4C, 0x57, 0x80) := by native_decide
/-- The idle loop's `jmp $8057` (I set): nothing but the cycle count and the tape changes. -/
theorem idle_step (X : Mach Tape) (hpc : X.p.regs.pc = idlePC)
    (hprg : ∀ a : UInt16, a < 0x8000 → X.p.prg a = prg.get! a.toNat) (hI : X.p.regs.p &&& CPU.FI ≠ 0) :
    (stepQ.run X).2.p.regs = X.p.regs ∧ (stepQ.run X).2.p.ram = X.p.ram ∧ (stepQ.run X).2.p.prg = X.p.prg ∧
    (stepQ.run X).2.ctrl = X.ctrl ∧ (stepQ.run X).2.p.bad = X.p.bad := by
  have e1 : X.p.prg 0x57 = 0x4C := by rw [hprg _ (by decide)]; exact (Prod.mk.inj prg57).1
  have e2 : X.p.prg 0x58 = 0x57 := by rw [hprg _ (by decide)]; exact (Prod.mk.inj (Prod.mk.inj prg57).2).1
  have e3 : X.p.prg 0x59 = 0x80 := by rw [hprg _ (by decide)]; exact (Prod.mk.inj (Prod.mk.inj prg57).2).2
  have k1 : (32855 : UInt16) &&& 32767 = 87 := by decide
  have k2 : (32856 : UInt16) &&& 32767 = 88 := by decide
  have k3 : (32857 : UInt16) &&& 32767 = 89 := by decide
  have k4 : (32855 + 1 : UInt16) &&& 32767 = 88 := by decide
  have k5 : (32855 + 1 + 1 : UInt16) &&& 32767 = 89 := by decide
  have k6 : ((87 : UInt8).toUInt16 ||| (128 : UInt8).toUInt16 <<< 8) = 32855 := by decide
  have k7 : ((32855 : UInt16) == 16405 || 32855 + 1 == 16405 || 32855 + 1 + 1 == 16405) = false := by decide
  obtain ⟨⟨⟨pc, a, x, y, s, p⟩, ram, prgf, cyc, bad⟩, ctrl, dev⟩ := X
  simp only at hpc hI e1 e2 e3
  subst hpc
  simp (config := {decide := true}) only [stepQ, CPU.fetch, CPU.exec, CPU.fetch16, StateT.run, bind, StateT.bind,
    CPU.getRegs, CPU.modRegs, CPU.rd, pure, StateT.pure, Bus.read, Bus.setRegs, Bus.regs, Mach.read, Plain.readable,
    Plain.memRead, Plain.inRam, idlePC, CPU.unsupported, Bus.unsupported, e1, e2, e3, hI, ite_false, ↓reduceIte,
    Bool.cond_true, Bool.cond_false, Bool.or_false, decide_false, decide_true, Bool.false_or, k1, k2, k3]
  have hI' : (p &&& CPU.FI == 0) = false := by simpa using hI
  simp only [k4, k5, e2, e3, k6, hI', Bool.false_eq_true, ↓reduceIte, Bool.or_assoc, k7, Bool.or_false]
  have k8 : ((32855:UInt16) == 16405 || ((32855 + 1 : UInt16) == 16405 || (32855+1+1 : UInt16) == 16405)) = false := by decide
  simp only [StateT.pure, k8, Bool.or_false]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `bad` clear after an instruction means its I check passed. -/
theorem stepQ_I (X : Mach Tape) (h : (stepQ.run X).2.p.bad = false) :
    (stepQ.run X).2.p.regs.p &&& CPU.FI ≠ 0 := by
  unfold stepQ at *
  simp only [TSim.run_bind] at *
  generalize (CPU.exec (CPU.fetch.run X).1).run (CPU.fetch.run X).2 = Y at *
  obtain ⟨u, Y⟩ := Y
  have e : StateT.run (CPU.getRegs (σ := Mach Tape)) (u, Y).snd = (Y.p.regs, Y) := rfl
  rw [e] at h ⊢
  intro hz
  by_cases c : (Y.p.regs.p &&& CPU.FI == 0) = true
  · simp only [c, ↓reduceIte] at h; cases h
  · simp only [c, Bool.false_eq_true, ↓reduceIte] at hz
    exact c (by simp [show (pure () : StateM (Mach Tape) Unit).run Y = ((), Y) from rfl] at hz; simp [hz])

/-- An observed NES without the hijack flag: what the rest of a run depends on. -/
structure WL where
  w : Watch
  log : List UInt8

instance : Bus WL where
  regs o := Bus.regs o.w
  setRegs o r := ⟨Bus.setRegs o.w r, o.log⟩
  read o a := ((Bus.read o.w a).1, ⟨(Bus.read o.w a).2, o.log ++ [(Bus.read o.w a).1]⟩)
  write o a b := ⟨Bus.write o.w a b, o.log⟩
  idle o := ⟨Bus.idle o.w, o.log⟩
  unsupported o := ⟨Bus.unsupported o.w, o.log⟩
  nmiPending o := Bus.nmiPending o.w
  clearNmiPending o := ⟨Bus.clearNmiPending o.w, o.log⟩
  nmiPolled o := Bus.nmiPolled o.w
  setNmiPolled o b := ⟨Bus.setNmiPolled o.w b, o.log⟩

def wl (o : Obs) : WL := ⟨o.w, o.log⟩

theorem wl_hom : Hom.IsHom wl where
  regs _ := rfl
  setRegs _ _ := rfl
  read _ _ := rfl
  write _ _ _ := rfl
  idle _ := rfl
  unsupported _ := rfl
  nmiPending _ := rfl
  clearNmiPending _ := rfl
  nmiPolled _ := rfl
  setNmiPolled _ _ := rfl

theorem wl_ostep (o : Obs) : wl (Glob.ostep o) = (CPU.step.run (wl o)).2 := by
  rw [Hom.step_run wl_hom]
  unfold Glob.ostep; split <;> rfl

end Smb.Hardware.Lem
