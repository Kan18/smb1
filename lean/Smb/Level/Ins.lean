import Smb.Level.Scroll

/-!
# Single instructions at any address

`nxt` for the instructions a cut needs. Each lemma takes the instruction's bytes and gives the next state; `Scroll.one`
puts them in a row. `Rom pc` says that the address is one `nxt` accepts.
-/
namespace Smb.Level.Ins
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader

theorem stack_7 (s : UInt8) : stack s &&& 0x7FF = stack s := by unfold stack; bv_decide
theorem stack_lt (s : UInt8) : stack s < 0x2000 := by unfold stack; bv_decide

theorem zp_lt (b : UInt8) : b.toUInt16 < 0x2000 := by bv_decide
theorem zp_7 (b : UInt8) : b.toUInt16 &&& 0x7FF = b.toUInt16 := by bv_decide
theorem zp_ge (b : UInt8) : ¬ 0x2000 ≤ b.toUInt16 := by bv_decide
theorem sub_ff (v : UInt8) : v + 255 = v - 1 := by bv_decide

structure Rom (pc : UInt16) : Prop where
  lo : 0x8000 ≤ pc
  hi : pc ≤ 0xFFF0
  no : pc ≠ 0x90CC

set_option hygiene false in
macro "ins1" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, r.lo, r.hi, r.no, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, Reader.applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, alu_4, nz_4, $ls,*]))

section
set_option maxRecDepth 20000
variable {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0)
include r hi

theorem lda_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xAD) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, m (base b c), x, y, s, nz p (m (base b c))⟩, m) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2]

theorem sta_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x8D) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, upd m (base b c) a) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, e3]

theorem lda_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA9) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, b, x, y, s, nz p b⟩, m) := by
  subst hn
  ins1 [h0, h1]

theorem cmp_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xC9) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, (aluFn 6 a b p).2⟩, m) := by
  subst hn
  have e : (if b ≤ a then p ||| CPU.FC else p &&& ~~~CPU.FC) &&& 4 ≠ 0 := by
    simp only [CPU.FC]; revert hi; split <;> bv_decide
  ins1 [h0, h1, aluFn, e]

theorem sbc_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xE9) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (aluFn 7 a b p).1, x, y, s, (aluFn 7 a b p).2⟩, m) := by
  subst hn
  ins1 [h0, h1]

/-- A branch on the flag `f`, taken when it is as `w` says. -/
theorem beq {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xF0) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    {n t : UInt16} (hn : pc + 2 = n) (ht : relTarget pc b = t)
    (hr : 0x8000 ≤ t ∧ t ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m =
      some (⟨if p &&& 2 ≠ 0 then t else n, a, x, y, s, p⟩, m) := by
  subst hn ht
  ins1 [h0, h1, hr.1, hr.2]

theorem bne {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xD0) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    {n t : UInt16} (hn : pc + 2 = n) (ht : relTarget pc b = t)
    (hr : 0x8000 ≤ t ∧ t ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m =
      some (⟨if p &&& 2 = 0 then t else n, a, x, y, s, p⟩, m) := by
  subst hn ht
  ins1 [h0, h1, hr.1, hr.2]

theorem bmi {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x30) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    {n t : UInt16} (hn : pc + 2 = n) (ht : relTarget pc b = t)
    (hr : 0x8000 ≤ t ∧ t ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m =
      some (⟨if p &&& 0x80 ≠ 0 then t else n, a, x, y, s, p⟩, m) := by
  subst hn ht
  ins1 [h0, h1, hr.1, hr.2]

theorem jsr {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x20) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) {n : UInt16} (hn : base b c = n)
    (hr : 0x8000 ≤ n ∧ n ≤ 0xFFF0) {u v : UInt8} (hu : ((pc + 2) >>> 8).toUInt8 = u) (hv : (pc + 2).toUInt8 = v) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s - 2, p⟩,
      upd (upd m (stack s) u) (stack (s - 1)) v) := by
  subst hn hu hv
  ins1 [h0, h1, h2, hr.1, hr.2, stack_7]

theorem rts {l h : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x60) (h1 : m (stack (s + 1)) = l)
    (h2 : m (stack (s + 2)) = h) {n : UInt16} (hn : base l h + 1 = n)
    (hr : 0x8000 ≤ base l h ∧ base l h ≤ 0xFFEF) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s + 2, p⟩, m) := by
  subst hn
  ins1 [h0, h1, h2, hr.1, hr.2, stack_7, stack_lt]
theorem lda_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA5) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, m b.toUInt16, x, y, s, nz p (m b.toUInt16)⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem ldx_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA6) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, m b.toUInt16, y, s, nz p (m b.toUInt16)⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem ldy_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA4) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, m b.toUInt16, s, nz p (m b.toUInt16)⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem ldx_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA2) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, b, y, s, nz p b⟩, m) := by
  subst hn
  ins1 [h0, h1]

theorem ldy_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xA0) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, b, s, nz p b⟩, m) := by
  subst hn
  ins1 [h0, h1]

theorem cpy_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xC0) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, (aluFn 6 y b p).2⟩, m) := by
  subst hn
  have e : (if b ≤ y then p ||| CPU.FC else p &&& ~~~CPU.FC) &&& 4 ≠ 0 := by
    simp only [CPU.FC]; revert hi; split <;> bv_decide
  ins1 [h0, h1, aluFn, e]

theorem sta_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x85) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, upd m b.toUInt16 a) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7, zp_ge]

theorem sty_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x84) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, upd m b.toUInt16 y) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7, zp_ge]

theorem adc_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x65) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (aluFn 3 a (m b.toUInt16) p).1, x, y, s, (aluFn 3 a (m b.toUInt16) p).2⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem inx (h0 : prg (pc &&& 0x7FFF) = 0xE8) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x + 1, y, s, nz p (x + 1)⟩, m) := by
  subst hn
  ins1 [h0]

theorem dex (h0 : prg (pc &&& 0x7FFF) = 0xCA) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x - 1, y, s, nz p (x - 1)⟩, m) := by
  subst hn
  ins1 [h0, sub_ff]

theorem dey (h0 : prg (pc &&& 0x7FFF) = 0x88) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y - 1, s, nz p (y - 1)⟩, m) := by
  subst hn
  ins1 [h0, sub_ff]

theorem clc (h0 : prg (pc &&& 0x7FFF) = 0x18) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p &&& ~~~1⟩, m) := by
  subst hn
  have e : (p &&& ~~~(1 : UInt8)) &&& 4 = p &&& 4 := by bv_decide
  ins1 [h0, e]

theorem sty_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x8C) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, upd m (base b c) y) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e3 : ¬ 0x2000 ≤ base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  ins1 [h0, h1, h2, e1, e2, e3]

theorem bpl {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x10) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    {n t : UInt16} (hn : pc + 2 = n) (ht : relTarget pc b = t)
    (hr : 0x8000 ≤ t ∧ t ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m =
      some (⟨if p &&& 0x80 = 0 then t else n, a, x, y, s, p⟩, m) := by
  subst hn ht
  ins1 [h0, h1, hr.1, hr.2]

theorem jmp {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x4C) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) {n : UInt16} (hn : base b c = n) (hr : 0x8000 ≤ n ∧ n ≤ 0xFFF0) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p⟩, m) := by
  subst hn
  ins1 [h0, h1, h2, hr.1, hr.2]
end

/-! ## Flags -/

theorem cmp_z (a m p : UInt8) : (aluFn 6 a m p).2 &&& 2 ≠ 0 ↔ a = m := by
  simp only [aluFn, nz, CPU.FN, CPU.FZ, CPU.FC]
  bv_decide
theorem cmp_n (a m p : UInt8) : (aluFn 6 a m p).2 &&& 0x80 = (a - m) &&& 0x80 := by
  simp only [aluFn, nz, CPU.FN, CPU.FZ, CPU.FC]
  bv_decide
theorem cmp_c (a m p : UInt8) : (aluFn 6 a m p).2 &&& 1 = if m ≤ a then 1 else 0 := by
  simp only [aluFn, nz, CPU.FN, CPU.FZ, CPU.FC]
  bv_decide
theorem cmp_3C (a m p : UInt8) : (aluFn 6 a m p).2 &&& 0x3C = p &&& 0x3C := by
  simp only [aluFn, nz, CPU.FN, CPU.FZ, CPU.FC]
  bv_decide
theorem sbc_val (a m p : UInt8) (h : p &&& 1 = 1) : (aluFn 7 a m p).1 = a - m := by
  simp only [aluFn, CPU.FC, CPU.FV]
  bv_decide
theorem sbc_3C (a m p : UInt8) : (aluFn 7 a m p).2 &&& 0x3C = p &&& 0x3C := by
  simp only [aluFn, Scroll.nz_3C, CPU.FC, CPU.FV]
  bv_decide
theorem nz_2 (p v : UInt8) : nz p v &&& 2 = 0 ↔ v ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  bv_decide
theorem nz_n (p v : UInt8) : nz p v &&& 0x80 = v &&& 0x80 := by
  simp only [nz, CPU.FN, CPU.FZ]
  bv_decide
theorem irq {p : UInt8} (h : p &&& 0x3C = 0x24) : p &&& 4 ≠ 0 := by bv_decide
end Smb.Level.Ins
