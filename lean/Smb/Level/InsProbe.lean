import Smb.Level.Ins

/-!
# More single instructions: shifts, the stack, and indexed reads

What the block-buffer probe `$E3E8` and `GetBlockBufferAddr` need besides `Smb.Level.Ins`. An indexed read of the
cartridge takes the byte it finds as a hypothesis.
-/
namespace Smb.Level.Ins
open Smb Smb.Abs Smb.Plan Smb.Mach Smb.Hardware Smb.Sim Smb.Sim.Reader

section
set_option maxRecDepth 20000
variable {prg : Ram} {pc : UInt16} (r : Rom pc) {a x y s p : UInt8} {m : Ram} (hi : p &&& 4 ≠ 0)
include r hi

theorem iny (h0 : prg (pc &&& 0x7FFF) = 0xC8) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y + 1, s, nz p (y + 1)⟩, m) := by
  subst hn
  ins1 [h0]

theorem tay (h0 : prg (pc &&& 0x7FFF) = 0xA8) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, a, s, nz p a⟩, m) := by
  subst hn
  ins1 [h0]

theorem sec (h0 : prg (pc &&& 0x7FFF) = 0x38) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, p ||| 1⟩, m) := by
  subst hn
  have e : (p ||| (1 : UInt8)) &&& 4 = p &&& 4 := by bv_decide
  ins1 [h0, e]

/-- The flags after `bit`. -/
def bitP (a v p : UInt8) : UInt8 := (p &&& ~~~(CPU.FN ||| CPU.FV ||| CPU.FZ)) ||| (v &&& (CPU.FN ||| CPU.FV)) ||| (if a &&& v == 0 then CPU.FZ else 0)

omit r hi in
theorem bit_3C (a v p : UInt8) : bitP a v p &&& 0x3C = p &&& 0x3C := by
  simp only [bitP, CPU.FN, CPU.FV, CPU.FZ]
  split <;> bv_decide

theorem bit_abs {b c : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x2C) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hr : base b c < 0x800) {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s, bitP a (m (base b c)) p⟩, m) := by
  subst hn
  have e1 : base b c < 0x2000 := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e2 : base b c &&& 0x7FF = base b c := by revert hr; generalize base b c = i; intro hr; bv_decide
  have e : bitP a (m (base b c)) p &&& 4 ≠ 0 := by
    have := bit_3C a (m (base b c)) p
    revert this hi
    generalize bitP a (m (base b c)) p = q
    intro hi h; bv_decide
  unfold bitP at e ⊢
  ins1 [h0, h1, h2, e1, e2]
  simpa using e

theorem lsr (h0 : prg (pc &&& 0x7FFF) = 0x4A) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a >>> 1, x, y, s, nz ((p &&& ~~~CPU.FC) ||| (a &&& 1)) (a >>> 1)⟩, m) := by
  subst hn
  have e : ((p &&& ~~~CPU.FC) ||| (a &&& 1)) &&& 4 ≠ 0 := by simp only [CPU.FC]; bv_decide
  ins1 [h0, shiftFn, e]

theorem ror (h0 : prg (pc &&& 0x7FFF) = 0x6A) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (a >>> 1) ||| ((p &&& CPU.FC) <<< 7), x, y, s,
      nz ((p &&& ~~~CPU.FC) ||| (a &&& 1)) ((a >>> 1) ||| ((p &&& CPU.FC) <<< 7))⟩, m) := by
  subst hn
  have e : ((p &&& ~~~CPU.FC) ||| (a &&& 1)) &&& 4 ≠ 0 := by simp only [CPU.FC]; bv_decide
  ins1 [h0, shiftFn, e]

theorem and_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x29) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a &&& b, x, y, s, nz p (a &&& b)⟩, m) := by
  subst hn
  ins1 [h0, h1, aluFn]

theorem ora_zp {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x05) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a ||| m b.toUInt16, x, y, s, nz p (a ||| m b.toUInt16)⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7, aluFn]

theorem adc_imm {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x69) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (aluFn 3 a b p).1, x, y, s, (aluFn 3 a b p).2⟩, m) := by
  subst hn
  ins1 [h0, h1]

/-- Zero page with X = 0. -/
theorem adc_zp0 {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x75) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, 0, y, s, p⟩ m = some (⟨n, (aluFn 3 a (m b.toUInt16) p).1, 0, y, s, (aluFn 3 a (m b.toUInt16) p).2⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem lda_zp0 {b : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xB5) (h1 : prg (pc + 1 &&& 0x7FFF) = b) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, 0, y, s, p⟩ m = some (⟨n, m b.toUInt16, 0, y, s, nz p (m b.toUInt16)⟩, m) := by
  subst hn
  ins1 [h0, h1, zp_lt, zp_7]

theorem pha (h0 : prg (pc &&& 0x7FFF) = 0x48) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, a, x, y, s - 1, p⟩, upd m (stack s) a) := by
  subst hn
  ins1 [h0, stack_7]

theorem pla {v : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x68) (h1 : m (stack (s + 1)) = v) {n : UInt16} (hn : pc + 1 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, v, x, y, s + 1, nz p v⟩, m) := by
  subst hn
  ins1 [h0, h1, stack_7, stack_lt]

/-- `lda table,y` in the cartridge. -/
theorem lda_rom {b c v : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xB9) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hb : 0x8000 ≤ base b c ∧ base b c ≤ 0xFE00) (hv : prg (base b c + y.toUInt16 &&& 0x7FFF) = v)
    {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, v, x, y, s, nz p v⟩, m) := by
  subst hn
  have e1 : ¬ base b c + y.toUInt16 < 0x2000 := by revert hb; generalize base b c = i; intro hb; bv_decide
  ins1 [h0, h1, h2, e1, hb.1, hv]

theorem adc_rom {b c v : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0x79) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (h2 : prg (pc + 2 &&& 0x7FFF) = c) (hb : 0x8000 ≤ base b c ∧ base b c ≤ 0xFE00) (hv : prg (base b c + y.toUInt16 &&& 0x7FFF) = v)
    {n : UInt16} (hn : pc + 3 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, (aluFn 3 a v p).1, x, y, s, (aluFn 3 a v p).2⟩, m) := by
  subst hn
  have e1 : ¬ base b c + y.toUInt16 < 0x2000 := by revert hb; generalize base b c = i; intro hb; bv_decide
  ins1 [h0, h1, h2, e1, hb.1, hv]

/-- `lda (b),y` in RAM. -/
theorem lda_indy {b l h : UInt8} (h0 : prg (pc &&& 0x7FFF) = 0xB1) (h1 : prg (pc + 1 &&& 0x7FFF) = b)
    (hl : m b.toUInt16 = l) (hh : m (b + 1).toUInt16 = h) (hb : base l h ≤ 0x1F00) {n : UInt16} (hn : pc + 2 = n) :
    nxt prg ⟨pc, a, x, y, s, p⟩ m = some (⟨n, m (base l h + y.toUInt16 &&& 0x7FF), x, y, s, nz p (m (base l h + y.toUInt16 &&& 0x7FF))⟩, m) := by
  subst hn
  have e1 : base l h + y.toUInt16 < 0x2000 := by revert hb; generalize base l h = i; intro hb; bv_decide
  have e : (b + 1).toUInt16 = (b.toUInt16 + 1) % 256 := by bv_decide
  have e2 : (b.toUInt16 + 1) % 256 &&& 0x7FF = (b.toUInt16 + 1) % 256 := by bv_decide
  have e3 : (b.toUInt16 + 1) % 256 < 0x2000 := by bv_decide
  rw [e] at hh
  ins1 [h0, h1, zp_lt, zp_7, hl, hh, e1, e2, e3, hb]
end

/-! ## Flags -/

theorem sec_3C (p : UInt8) : (p ||| 1) &&& 0x3C = p &&& 0x3C := by bv_decide
theorem sec_c (p : UInt8) : (p ||| 1) &&& 1 = 1 := by bv_decide
theorem shift_3C (a p w : UInt8) : nz ((p &&& ~~~CPU.FC) ||| (a &&& 1)) w &&& 0x3C = p &&& 0x3C := by
  rw [Scroll.nz_3C]; simp only [CPU.FC]; bv_decide
theorem shift_c (a p w : UInt8) : nz ((p &&& ~~~CPU.FC) ||| (a &&& 1)) w &&& 1 = a &&& 1 := by
  rw [Reader.nz_c]; simp only [CPU.FC]; bv_decide
theorem adc_val (a m p : UInt8) : (aluFn 3 a m p).1 = a + m + (p &&& 1) := by
  simp only [aluFn, CPU.FC, CPU.FV]
  bv_decide

end Smb.Level.Ins
