import Smb.Mach.Abs
import Smb.Sim.Leaf

/-!
# A pure one-instruction model that `Mach δ` follows, for every device

`nxt prg r ram` is one instruction as a function of the registers and RAM. It is `some` only when the instruction
is safe on `Mach`, and then it gives the next registers and RAM:

* a hardware store (`ioKind`, `ioAddrOk`, `ioOkState`) leaves RAM alone, and its registers are `eval`'s;
* any other instruction must pass `step_eval`'s conditions (known opcode, `accessOk`, I flag kept), and gives
  `evalS`'s registers and writes.

It also asks for what `Good` asks: a ROM PC, not `$90CC`, not a read-modify-write of PPU register 0, and the I
flag set.

`ms_step` proves that `Mach δ` follows `nxt` one instruction at a time, for every device. `ms_run` proves the same
for `nrun`, its iterate. It does this through the existing step lemmas: `step_eval` with the transfer lemma
`step_p` for ordinary instructions, and `io_step` for hardware stores. Loads that may read a register (`anyLoad`
outside RAM and ROM) are not covered. A caller steps those separately with `load_step`.

Written for the VRAM reader (cert, R1); nothing in it is specific to the reader.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach

abbrev Ram := UInt16 → UInt8

/-- The plain state with these registers, RAM and ROM. -/
def pl (prg : Ram) (r : Regs) (ram : Ram) : Plain := ⟨r, ram, prg, 0, false⟩

/-- The operand of an absolute instruction at `r.pc`. -/
def rmwBase (prg : Ram) (r : Regs) : UInt16 :=
  (prg (r.pc + 1 &&& 0x7FFF)).toUInt16 ||| (prg (r.pc + 2 &&& 0x7FFF)).toUInt16 <<< 8

/-- One safe instruction, or `none`. -/
def nxt (prg : Ram) (r : Regs) (ram : Ram) : Option (Regs × Ram) :=
  let s := pl prg r ram
  let op := prg (r.pc &&& 0x7FFF)
  let k := decode op
  if 0x8000 ≤ r.pc ∧ r.pc ≤ 0xFFF0 ∧ r.pc ≠ 0x90CC ∧ r.p &&& 4 ≠ 0 ∧
      (rmwAbs op = false ∨ Plan.Mach.isCtrl (rmwBase prg r) = false) ∧
      (rmwAbsX op = false ∨ Plan.Mach.isCtrl (rmwBase prg r + r.x.toUInt16) = false) then
    if ioKind k = true ∧ ioAddrOk k (b1Of s) (b2Of s) r = true ∧ ioOkState k (b1Of s) (b2Of s) r = true then
      some ((eval k (b1Of s) (b2Of s) r 0 0 0).regs, ram)
    else if k ≠ .unknown ∧ accessOk k (b1Of s) (b2Of s) r (loOf s k) (hiOf s k) = true ∧
        (evalS s k).regs.p &&& 4 ≠ 0 then
      some ((evalS s k).regs, applyW ram (evalS s k).wr)
    else none
  else none

/-- `n` safe instructions, each executed at a PC in `D`. -/
def nrun (prg : Ram) (D : UInt16 → Bool) : Nat → Regs → Ram → Option (Regs × Ram)
  | 0, r, ram => some (r, ram)
  | n + 1, r, ram =>
    if D r.pc then
      match nxt prg r ram with
      | some (r', ram') => nrun prg D n r' ram'
      | none => none
    else none

theorem nrun_add (prg : Ram) (D : UInt16 → Bool) : ∀ (m n : Nat) (r : Regs) (ram : Ram),
    nrun prg D (m + n) r ram = (nrun prg D m r ram).bind (fun q => nrun prg D n q.1 q.2)
  | 0, n, r, ram => by simp [nrun]
  | m + 1, n, r, ram => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [nrun]
    split
    · cases nxt prg r ram with
      | none => rfl
      | some q => exact nrun_add prg D m n q.1 q.2
    · rfl

theorem nrun_trans {prg : Ram} {D : UInt16 → Bool} {m n : Nat} {r r' : Regs} {ram ram' : Ram}
    {res : Option (Regs × Ram)} (h : nrun prg D m r ram = some (r', ram')) (h2 : nrun prg D n r' ram' = res) :
    nrun prg D (m + n) r ram = res := by
  rw [nrun_add, h]; exact h2

/-- One step of `nrun`, for stepping through code. -/
theorem nrun_step_trans {prg : Ram} {D : UInt16 → Bool} {n : Nat} {r r' : Regs} {ram ram' : Ram}
    {res : Option (Regs × Ram)} (hD : D r.pc = true)
    (h : nxt prg r ram = some (r', ram')) (h2 : nrun prg D n r' ram' = res) : nrun prg D (n + 1) r ram = res := by
  simp only [nrun, hD, h, ite_true]; exact h2

variable {δ : Type} [Device δ]

/-- The machine is at registers `r` and RAM `ram`, with ROM `prg`, not `bad`, NMIs off. -/
structure MS (prg : Ram) (t : Mach δ) (r : Regs) (ram : Ram) : Prop where
  regs : t.p.regs = r
  ram : t.p.ram = ram
  prg : t.p.prg = prg
  bad : t.p.bad = false
  nmi : t.ctrl &&& 0x80 = 0

theorem pc_rom1 {pc : UInt16} (h0 : 0x8000 ≤ pc) (h2 : pc ≤ 0xFFF0) : 0x8000 ≤ pc + 1 ∧ 0x8000 ≤ pc + 2 := by
  constructor <;> bv_decide

theorem mem_rom {prg : Ram} {t : Mach δ} {r : Regs} {ram : Ram} (h : MS prg t r ram) {a : UInt16} (ha : 0x8000 ≤ a) :
    memAt (Mach.run 0 t) a = prg (a &&& 0x7FFF) := by
  show Plain.memRead t.p.ram t.p.prg a = _
  rw [h.prg]
  have : Plain.inRam a = false := by
    simp only [Plain.inRam, decide_eq_false_iff_not, UInt16.not_lt]
    exact UInt16.le_trans (by decide) ha
  simp [Plain.memRead, this]

/-- The first instruction is not a read-modify-write of PPU register 0. -/
theorem not_rmwCtrl {prg : Ram} {t : Mach δ} {r : Regs} {ram : Ram} (h : MS prg t r ram) (h0 : 0x8000 ≤ r.pc)
    (h2 : r.pc ≤ 0xFFF0)
    (hrm : rmwAbs (prg (r.pc &&& 0x7FFF)) = false ∨ Plan.Mach.isCtrl (rmwBase prg r) = false)
    (hrx : rmwAbsX (prg (r.pc &&& 0x7FFF)) = false ∨ Plan.Mach.isCtrl (rmwBase prg r + r.x.toUInt16) = false) :
    ¬ RmwCtrl t 0 := by
  have hpc : t.p.regs.pc = r.pc := by rw [h.regs]
  have hpc' : (Mach.run 0 t).p.regs.pc = r.pc := hpc
  obtain ⟨q1, q2⟩ := pc_rom1 h0 h2
  intro hR
  simp only [RmwCtrl] at hR
  rw [hpc', mem_rom h h0, mem_rom h q1, mem_rom h q2] at hR
  rcases hR with ⟨h1, hc⟩ | ⟨h1, hcx⟩
  · rcases hrm with e | e
    · rw [e] at h1; exact absurd h1 (by decide)
    · unfold rmwBase at e; rw [e] at hc; exact absurd hc (by decide)
  · rcases hrx with e | e
    · rw [e] at h1; exact absurd h1 (by decide)
    · have hx : (Mach.run 0 t).p.regs.x = r.x := by show t.p.regs.x = r.x; rw [h.regs]
      unfold rmwBase at e; rw [hx, e] at hcx; exact absurd hcx (by decide)

/-- **One instruction.** -/
theorem ms_step {prg : Ram} {t : Mach δ} {r r' : Regs} {ram ram' : Ram} (h : MS prg t r ram)
    (e : nxt prg r ram = some (r', ram')) : MS prg (CPU.step.run t).2 r' ram' ∧ Good t 0 := by
  obtain ⟨hr, hram, hprg, hbad, hnmi⟩ := h
  have hp : t.p = { t.p with regs := r, ram := ram, prg := prg } := by rw [← hr, ← hram, ← hprg]
  simp only [nxt] at e
  split at e
  case isFalse => simp at e
  rename_i hg
  obtain ⟨h0, h2, h9, hi, hrm, hrx⟩ := hg
  have hpc : t.p.regs.pc = r.pc := by rw [hr]
  have hop : t.p.prg (t.p.regs.pc &&& 0x7FFF) = prg (r.pc &&& 0x7FFF) := by rw [hprg, hpc]
  have good : Good t 0 → MS prg (CPU.step.run t).2 r' ram' → MS prg (CPU.step.run t).2 r' ram' ∧ Good t 0 :=
    fun g m => ⟨m, g⟩
  have g0 : ∀ c : UInt8, (CPU.step.run t).2.ctrl &&& 0x80 = 0 →
      (CPU.step.run t).2.ctrl = c → Good t 0 := by
    intro _ hc _
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0x8000 ≤ t.p.regs.pc; rw [hpc]; exact h0
    · show t.p.regs.pc ≠ 0x90CC; rw [hpc]; exact h9
    · exact not_rmwCtrl ⟨hr, hram, hprg, hbad, hnmi⟩ h0 h2 hrm hrx
    · show ((Mach.run 1 t).ctrl &&& 0x80 != 0) = false
      show ((CPU.step.run t).2.ctrl &&& 0x80 != 0) = false
      rw [hc]; rfl
  split at e
  · -- a hardware store
    rename_i hio
    obtain ⟨hk, hok, hm⟩ := hio
    cases e
    have hrel := Smb.Mach.relM_self t hbad
    have h0' : 0x8000 ≤ t.p.regs.pc := by rw [hpc]; exact h0
    have h2' : t.p.regs.pc ≤ 0xFFF0 := by rw [hpc]; exact h2
    have hi' : t.p.regs.p &&& 4 ≠ 0 := by rw [hr]; exact hi
    have hb1 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = b1Of (pl prg r ram) := by rw [hprg, hpc]; rfl
    have hb2 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = b2Of (pl prg r ram) := by rw [hprg, hpc]; rfl
    have hv := Smb.Mach.io_step hrel h0' h2' (by rw [hop]; exact hk) (by rw [hop, hb1, hb2, hr]; exact hok)
      (by rw [hop, hb1, hb2, hr]; exact hm) hi'
    rw [hop, hb1, hb2, hr] at hv
    have hc : (CPU.step.run t).2.ctrl &&& 0x80 = 0 := by
      rcases hv.ctrl with e | e
      · rw [e]; exact hnmi
      · exact e
    refine good (g0 _ hc rfl) ⟨hv.regs, hv.ram.trans hram, hv.prg.trans hprg, hv.bad, hc⟩
  · split at e
    case isFalse => simp at e
    rename_i _ hpl
    obtain ⟨hk, hok, hi2⟩ := hpl
    cases e
    have hs : pl prg r ram = { t.p with cyc := 0, bad := false } := by
      unfold pl; rw [hp]
    have h0' : 0x8000 ≤ t.p.regs.pc := by rw [hpc]; exact h0
    have h2' : t.p.regs.pc ≤ 0xFFF0 := by rw [hpc]; exact h2
    have hi' : t.p.regs.p &&& 4 ≠ 0 := by rw [hr]; exact hi
    have ev : ∀ k, evalS t.p k = evalS (pl prg r ram) k := by intro k; rw [hp]; rfl
    have ea : ∀ k, accessOk k (b1Of t.p) (b2Of t.p) t.p.regs (loOf t.p k) (hiOf t.p k) =
        accessOk k (b1Of (pl prg r ram)) (b2Of (pl prg r ram)) r (loOf (pl prg r ram) k) (hiOf (pl prg r ram) k) := by
      intro k; rw [hp]; rfl
    have hst := step_eval t.p h0' h2' hi' (by rw [hop]; exact hk) (by rw [hop, ea]; exact hok)
      (by rw [hop, ev]; exact hi2)
    rw [hop, ev] at hst
    obtain ⟨sr, sp, sram, sb⟩ := hst
    have hb : (CPU.step.run t.p).2.bad = false := by rw [sb]; exact hbad
    have e1 := step_p t hb
    have e2 := step_ctrl t hb
    have hc : (CPU.step.run t).2.ctrl &&& 0x80 = 0 := by rw [e2]; exact hnmi
    refine good (g0 _ hc rfl) ⟨by rw [e1, sr], by rw [e1, sram, hram], by rw [e1, sp, hprg], by rw [e1]; exact hb, hc⟩

theorem nz_i (p v : UInt8) (h : p &&& 4 ≠ 0) : nz p v &&& 4 ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]; revert h; bv_decide (config := { enums := false })

/-- The first instruction is good when its PC is in ROM, not `$90CC`, not a read-modify-write, and NMIs stay off. -/
theorem good0 {prg : Ram} {t : Mach δ} {r : Regs} {ram : Ram} (h : MS prg t r ram) (h0 : 0x8000 ≤ r.pc)
    (h2 : r.pc ≤ 0xFFF0) (h9 : r.pc ≠ 0x90CC) (hrm : rmwAbs (prg (r.pc &&& 0x7FFF)) = false)
    (hrx : rmwAbsX (prg (r.pc &&& 0x7FFF)) = false)
    (hc : (CPU.step.run t).2.ctrl &&& 0x80 = 0) : Good t 0 := by
  have hpc : t.p.regs.pc = r.pc := by rw [h.regs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0x8000 ≤ t.p.regs.pc; rw [hpc]; exact h0
  · show t.p.regs.pc ≠ 0x90CC; rw [hpc]; exact h9
  · exact not_rmwCtrl h h0 h2 (Or.inl hrm) (Or.inl hrx)
  · show ((CPU.step.run t).2.ctrl &&& 0x80 != 0) = false
    rw [hc]; rfl

/-- **A load that may read a device register** (`anyLoad`, not `$4015`): some value `v` is read; RAM is kept. -/
theorem ms_load {prg : Ram} {t : Mach δ} {r : Regs} {ram : Ram} (h : MS prg t r ram) (h0 : 0x8000 ≤ r.pc)
    (h2 : r.pc ≤ 0xFFF0) (h9 : r.pc ≠ 0x90CC) (hi : r.p &&& 4 ≠ 0)
    (hrm : rmwAbs (prg (r.pc &&& 0x7FFF)) = false) (hrx : rmwAbsX (prg (r.pc &&& 0x7FFF)) = false)
    (hk : anyLoad (decode (prg (r.pc &&& 0x7FFF))) = true)
    (hm : loadOkState (decode (prg (r.pc &&& 0x7FFF))) (prg (r.pc + 1 &&& 0x7FFF)) (prg (r.pc + 2 &&& 0x7FFF)) r
      (Plain.memRead ram prg (prg (r.pc + 1 &&& 0x7FFF) + 1).toUInt16) = true) :
    ∃ v, MS prg (CPU.step.run t).2 (eval (decode (prg (r.pc &&& 0x7FFF))) 0 0 r 0 0 v).regs ram ∧ Good t 0 := by
  have hrel := Smb.Mach.relM_self t h.bad
  have hpc : t.p.regs.pc = r.pc := by rw [h.regs]
  have e1 : t.p.prg (t.p.regs.pc &&& 0x7FFF) = prg (r.pc &&& 0x7FFF) := by rw [h.prg, hpc]
  have e2 : t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) = prg (r.pc + 1 &&& 0x7FFF) := by rw [h.prg, hpc]
  have e3 : t.p.prg (t.p.regs.pc + 2 &&& 0x7FFF) = prg (r.pc + 2 &&& 0x7FFF) := by rw [h.prg, hpc]
  have hmr : Plain.memRead t.p.ram t.p.prg (t.p.prg (t.p.regs.pc + 1 &&& 0x7FFF) + 1).toUInt16 =
      Plain.memRead ram prg (prg (r.pc + 1 &&& 0x7FFF) + 1).toUInt16 := by rw [e2, h.ram, h.prg]
  obtain ⟨v, hv⟩ := Smb.Mach.load_step hrel (by rw [hpc]; exact h0) (by rw [hpc]; exact h2) (by rw [e1]; exact hk)
    (by rw [e1, e2, e3, h.ram, h.prg, h.regs]; exact hm) (fun v => by rw [h.regs]; exact nz_i _ v hi)
  rw [e1, h.regs] at hv
  have hc : (CPU.step.run t).2.ctrl &&& 0x80 = 0 := by
    rcases hv.ctrl with e | e
    · rw [e]; exact h.nmi
    · exact e
  exact ⟨v, ⟨hv.regs, hv.ram.trans h.ram, hv.prg.trans h.prg, hv.bad, hc⟩, good0 h h0 h2 h9 hrm hrx hc⟩

/-- **`n` instructions.** Every prefix is good and not `bad`, and the machine is where `nrun` says after them. -/
theorem ms_run {prg : Ram} {D : UInt16 → Bool} : ∀ (n : Nat) {t : Mach δ} {r r' : Regs} {ram ram' : Ram},
    MS prg t r ram → nrun prg D n r ram = some (r', ram') →
    MS prg (Mach.run n t) r' ram' ∧
      ∀ j, j < n → Good t j ∧ D (pcAt t j) = true ∧ (Mach.run j t).p.bad = false
  | 0, t, r, r', ram, ram', h, e => by
    simp only [nrun, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | n + 1, t, r, r', ram, ram', h, e => by
    simp only [nrun] at e
    split at e
    case isFalse => simp at e
    rename_i hD
    split at e
    case h_2 => simp at e
    rename_i r1 ram1 e1
    obtain ⟨h1, g0⟩ := ms_step h e1
    obtain ⟨hn, hall⟩ := ms_run n h1 e
    refine ⟨hn, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨g0, by show D t.p.regs.pc = true; rw [h.regs]; exact hD, h.bad⟩
    | succ j =>
      obtain ⟨gj, dj, bj⟩ := hall j (by omega)
      refine ⟨by rw [show j + 1 = 1 + j by omega]; exact (good_add t 1 j).mpr gj, ?_, bj⟩
      rw [show j + 1 = 1 + j by omega, pcAt_add]; exact dj

end Smb.Sim.Reader
