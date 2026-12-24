import Smb.Sim.Timer.Code

/-!
# `RunGameTimer`'s tick path on the pure step model (`nrun`), blocks

From the `jsr` at `$AF35` (S = `$F9`) to the `jmp $8F06` (`$B797`), S = `$F7`, for the tick that does not run out of
time. Pattern and helpers: the W4/W6 blocks (`Writer/ColorCode.lean`, `Writer/StatusCode.lean`).
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Sim.Reader

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tJsrS (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inGT 1 ⟨0xAF35, a, X, Y, s, p⟩ R = some (⟨base 0x4F 0xB7, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xAF) (stack (s + -1) &&& 2047) 0x37) := by
  tc
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gAF35, gAF36, gAF37]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

theorem stF9' : (stack 0xF9 &&& 2047) = 0x1F9 ∧ (stack ((0xF9 : UInt8) + -1) &&& 2047) = 0x1F8 ∧
    base 0x4F 0xB7 = 0xB74F ∧ (0xF9 : UInt8) + -2 = 0xF7 := by simp only [base, stack]; decide

/-- `jsr $B74F` at `$AF35`, S = `$F9`: `$AF37` pushed at `$1F9`/`$1F8`. -/
theorem tJsr (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inGT 1 ⟨0xAF35, a, X, Y, 0xF9, p⟩ R =
      some (⟨0xB74F, a, X, Y, 0xF7, p⟩, upd (upd R 0x1F9 0xAF) 0x1F8 0x37) := by
  have h := tJsrS prg hc a X Y 0xF9 p R hi
  obtain ⟨e1, e2, e3, e4⟩ := stF9'
  rw [e1, e2, e3, e4] at h
  exact h

theorem cmp_c_set {a m : UInt8} (h : m ≤ a) (p : UInt8) : (aluFn 6 a m p).2 &&& 1 = 1 := by
  rw [cmp_eq, nz_c]; simp [show a ≥ m from h, c_or1]
theorem cmp_c_clr {a m : UInt8} (h : a < m) (p : UInt8) : (aluFn 6 a m p).2 &&& 1 = 0 := by
  rw [cmp_eq, nz_c]; simp [show ¬ a ≥ m from UInt8.not_le.mpr h, c_clr]
theorem cmp_z {a m : UInt8} (h : a ≠ m) (p : UInt8) : ((aluFn 6 a m p).2 &&& 2 = 0) := by
  rw [cmp_eq, nz_z]; intro e; exact h (by revert e; bv_decide)
theorem cmp_fst (a m p : UInt8) : (aluFn 6 a m p).1 = a := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The gate `$B74F`-`$B768`, all tests passed: on to the clock test at `$B769`. -/
theorem tGate (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h0 : R 0x770 ≠ 0) (h1 : 8 ≤ R 0x0E) (h2 : R 0x0E ≠ 0x0B) (h3 : R 0xB5 < 2) (h4 : R 0x787 = 0) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 12 ⟨0xB74F, a, X, Y, s, p⟩ R = some (⟨0xB769, a', X, Y, s, p'⟩, R) := by
  have c1 := cmp_c_set h1
  have c2 := cmp_z h2
  have c3 := cmp_c_clr h3
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB74F, gB750, gB751]
    nx [gB752, gB753, nz_z, h0]
    nx [gB754, gB755]
    nx [gB756, gB757]
    nx [gB758, gB759, c1]
    nx [gB75A, gB75B, cmp_fst]
    nx [gB75C, gB75D, c2]
    nx [gB75E, gB75F]
    nx [gB760, gB761]
    nx [gB762, gB763, c3]
    nx [gB764, gB765, gB766]
    nx [gB767, gB768, h4]
    rfl
  case f => simp [nz_4, hi, alu_4]

theorem ora_z (a m p : UInt8) : ((aluFn 0 a m p).2 &&& 2 = 0) ↔ a ||| m ≠ 0 := by
  simp only [aluFn]; exact nz_z _ _

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The clock test `$B769`-`$B773`, the clock not 000: on to `$B774`. -/
theorem tNZ (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h : R 0x7F8 ||| R 0x7F9 ||| R 0x7FA ≠ 0) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 4 ⟨0xB769, a, X, Y, s, p⟩ R = some (⟨0xB774, a', X, Y, s, p'⟩, R) := by
  have hz := (ora_z (R 0x7F8 ||| R 0x7F9) (R 0x7FA) (aluFn 0 (R 0x7F8) (R 0x7F9) (nz p (R 0x7F8))).2).mpr h
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB769, gB76A, gB76B]
    nx [gB76C, gB76D, gB76E]
    nx [gB76F, gB770, gB771]
    nx [gB772, gB773, hz]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `ldy $7F8`, `dey`, `bne`: the hundreds digit is not 1. -/
theorem tH1 (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h : R 0x7F8 ≠ 1) :
    ∃ y' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 3 ⟨0xB774, a, X, Y, s, p⟩ R = some (⟨0xB786, a, X, y', s, p'⟩, R) := by
  have h' : R 0x7F8 + 255 ≠ 0 := by intro e; apply h; revert e; bv_decide
  tc
  refine ⟨?y1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB774, gB775, gB776]
    nx [gB777, neg1]
    nx [gB778, gB779, h']
    rfl
  case f => simp [nz_4, hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The hundreds digit is 1, the rest not 00: no hurry-up. -/
theorem tH2 (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h : R 0x7F8 = 1)
    (h2 : R 0x7F9 ||| R 0x7FA ≠ 0) :
    ∃ a' y' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 6 ⟨0xB774, a, X, Y, s, p⟩ R = some (⟨0xB786, a', X, y', s, p'⟩, R) := by
  have hz := fun q => (ora_z (R 0x7F9) (R 0x7FA) q).mpr h2
  tc
  refine ⟨?a1, ?y1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB774, gB775, gB776]
    nx [gB777, h]
    nx [gB778, gB779, h]
    nx [gB77A, gB77B, gB77C]
    nx [gB77D, gB77E, gB77F]
    nx [gB780, gB781, hz]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The clock reads 100: the hurry-up tune `$FC` := `$40`. -/
theorem tH3 (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h : R 0x7F8 = 1)
    (h2 : R 0x7F9 ||| R 0x7FA = 0) :
    ∃ y' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 8 ⟨0xB774, a, X, Y, s, p⟩ R = some (⟨0xB786, 0x40, X, y', s, p'⟩, upd R 0xFC 0x40) := by
  have hz : ∀ q, ¬ ((aluFn 0 (R 0x7F9) (R 0x7FA) q).2 &&& 2 = 0) := fun q e => (ora_z _ _ q).mp e h2
  tc
  refine ⟨?y1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB774, gB775, gB776]
    nx [gB777, h]
    nx [gB778, gB779, h]
    nx [gB77A, gB77B, gB77C]
    nx [gB77D, gB77E, gB77F]
    nx [gB780, gB781, hz]
    nx [gB782, gB783]
    nx [gB784, gB785]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `lda #$18`, `sta $787`, `ldy #$23`, `lda #$FF`, `sta $139`. -/
theorem tSet (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inGT 5 ⟨0xB786, a, X, Y, s, p⟩ R =
        some (⟨0xB792, 0xFF, X, 0x23, s, p'⟩, upd (upd R 0x787 0x18) 0x139 0xFF) := by
  tc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [gB786, gB787]
    nx [gB788, gB789, gB78A]
    nx [gB78B, gB78C]
    nx [gB78D, gB78E]
    nx [gB78F, gB790, gB791]
    rfl
  case f => simp [nz_4, hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tJsr2S (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inGT 1 ⟨0xB792, a, X, Y, s, p⟩ R = some (⟨base 0x5F 0x8F, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xB7) (stack (s + -1) &&& 2047) 0x94) := by
  tc
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, operandAddr, ea, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gB792, gB793, gB794]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

theorem stF7 : (stack 0xF7 &&& 2047) = 0x1F7 ∧ (stack ((0xF7 : UInt8) + -1) &&& 2047) = 0x1F6 ∧
    base 0x5F 0x8F = 0x8F5F ∧ (0xF7 : UInt8) + -2 = 0xF5 := by simp only [base, stack]; decide

/-- `jsr $8F5F` at `$B792`, S = `$F7`: `$B794` pushed at `$1F7`/`$1F6`. -/
theorem tJsr2 (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inGT 1 ⟨0xB792, a, X, Y, 0xF7, p⟩ R =
      some (⟨0x8F5F, a, X, Y, 0xF5, p⟩, upd (upd R 0x1F7 0xB7) 0x1F6 0x94) := by
  have h := tJsr2S prg hc a X Y 0xF7 p R hi
  obtain ⟨e1, e2, e3, e4⟩ := stF7
  rw [e1, e2, e3, e4] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `DigitsMathRoutine`'s prologue, `OperMode` ≠ 0: `ldx #5`, on to `AddModLoop` `$8F68`. -/
theorem tDM0 (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h0 : R 0x770 ≠ 0) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 4 ⟨0x8F5F, a, X, Y, s, p⟩ R = some (⟨0x8F68, a', 5, Y, s, p'⟩, R) := by
  have c0 := cmp_z h0
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F5F, g8F60, g8F61]
    nx [g8F62, g8F63]
    nx [g8F64, g8F65, c0]
    nx [g8F66, g8F67]
    rfl
  case f => simp [nz_4, hi, alu_4]

theorem adc_n (a m q : UInt8) (h : q &&& 1 = 0) : ((aluFn 3 a m q).2 &&& 128 = 0) ↔ (a + m) &&& 128 = 0 := by
  simp only [aluFn, CPU.FC, CPU.FV, nz, CPU.FN, CPU.FZ]; revert h; bv_decide

theorem clc_c (p : UInt8) : (p &&& 254) &&& 1 = 0 := by bv_decide
theorem clc_4 (p : UInt8) : (p &&& 254) &&& 4 = p &&& 4 := by bv_decide

theorem nzN (p v : UInt8) : (nz p v &&& (128 : UInt8) = 0) ↔ v &&& 128 = 0 := by
  simp only [nz, CPU.FN, CPU.FZ]; cases h : (v == 0) <;> simp <;> bv_decide

theorem dex_n {X : UInt8} (h : X ≤ 5) : ((X + 255) &&& 128 = 0) ↔ X ≠ 0 := by revert h; bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- One pass of `AddModLoop`, no carry and no borrow. -/
theorem tItP (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : X ≤ 5)
    (hy : Y ≤ 0x24)
    (hn : (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)) &&& 128 = 0)
    (hl : R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16) < 10) (pc : UInt16)
    (hpc : pc = if X = 0 then 0x8F7C else 0x8F68) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 10 ⟨0x8F68, a, X, Y, s, p⟩ R =
        some (⟨pc, a', X + 255, Y + 255, s, p'⟩,
          upd R (0x7D7 + Y.toUInt16) (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16))) := by
  have x1 := ix_lt 0x134 X (by decide)
  have x2 := ix_m 0x134 X (by decide)
  have x3 := ix_nge 0x134 X (by decide)
  have y1 := iy_lt Y hy
  have y2 := iy_m Y hy
  have c1 := cmp_c_clr hl
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F68, g8F69, g8F6A, x1, x2, x3, clc_4]
    nx [g8F6B, clc_4]
    nx [g8F6C, g8F6D, g8F6E, y1, y2, adc_c0, clc_c, clc_4]
    nx [g8F6F, g8F70, adc_n, clc_c, hn, clc_4]
    nx [g8F71, g8F72, adc_c0, clc_c, c1, clc_4]
    nx [g8F73, g8F74, adc_c0, clc_c, c1, clc_4]
    nx [g8F75, g8F76, g8F77, y1, y2, adc_c0, clc_c, cmp_fst, clc_4]
    nx [g8F78, clc_4]
    nx [g8F79, clc_4]
    nx [g8F7A, g8F7B, nzN, dex_n hx, clc_4]
    subst hpc
    try simp only [ite_not]
    rfl
  case f => simp [nz_4, hi, alu_4, clc_4]

theorem nz_n1 (p v : UInt8) (h : v &&& 128 ≠ 0) : ¬ (nz p v &&& (128 : UInt8) = 0) := by
  rw [nzN]; exact h
theorem sec_c (p : UInt8) : (p ||| 1) &&& 1 = 1 := by bv_decide
theorem sec_4 (p : UInt8) : (p ||| 1) &&& 4 = p &&& 4 := by bv_decide
theorem ne_133 (X Y : UInt8) (hx : X ≤ 5) (hy : Y ≤ 0x24) : (0x133 : UInt16) + X.toUInt16 ≠ 0x7D7 + Y.toUInt16 := by
  revert hx hy; bv_decide

theorem dec_fst (v p : UInt8) : (shiftFn 5 v p).1 = v + 255 := by
  show v - 1 = v + 255; bv_decide
theorem inc_fst (v p : UInt8) : (shiftFn 4 v p).1 = v + 1 := rfl

theorem sub10 (v : UInt8) : v - 10 = v + -10 := by bv_decide

theorem ctrl133 (X : UInt8) : Plan.Mach.isCtrl (0x133 + X.toUInt16) = false := by
  simp only [Plan.Mach.isCtrl]; bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- One pass of `AddModLoop` with a borrow (`BorrowOne` `$8F87`: `dec $0133,X`, digit := 9). -/
theorem tItB (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : X ≤ 5)
    (hy : Y ≤ 0x24)
    (hn : ¬ (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)) &&& 128 = 0) (pc : UInt16)
    (hpc : pc = if X = 0 then 0x8F7C else 0x8F68) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 11 ⟨0x8F68, a, X, Y, s, p⟩ R =
        some (⟨pc, a', X + 255, Y + 255, s, p'⟩,
          upd (upd R (0x133 + X.toUInt16) (R (0x133 + X.toUInt16) + 255)) (0x7D7 + Y.toUInt16) 9) := by
  have x1 := ix_lt 0x134 X (by decide)
  have x2 := ix_m 0x134 X (by decide)
  have x3 := ix_nge 0x134 X (by decide)
  have z1 := ix_lt 0x133 X (by decide)
  have z2 := ix_m 0x133 X (by decide)
  have z3 := ix_nge 0x133 X (by decide)
  have y1 := iy_lt Y hy
  have y2 := iy_m Y hy
  have ne := ne_133 X Y hx hy
  have cx := ctrl133 X
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F68, g8F69, g8F6A, x1, x2, x3, clc_4]
    nx [g8F6B, clc_4]
    nx [g8F6C, g8F6D, g8F6E, y1, y2, adc_c0, clc_c, clc_4]
    nx [g8F6F, g8F70, adc_n, clc_c, hn, clc_4]
    nx [g8F87, g8F88, g8F89, z1, z2, z3, rmwBase, cx, dec_fst, clc_4]
    nx [g8F8A, g8F8B, clc_4]
    nx [g8F8C, g8F8D, clc_4]
    nx [g8F75, g8F76, g8F77, y1, y2, clc_4, ne]
    nx [g8F78, clc_4]
    nx [g8F79, clc_4]
    nx [g8F7A, g8F7B, nzN, dex_n hx, clc_4]
    subst hpc
    try simp only [ite_not]
    rfl
  case f => simp [nz_4, hi, alu_4, clc_4, shift_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- One pass of `AddModLoop` with a carry (`CarryOne` `$8F8E`: digit − 10, `inc $0133,X`). -/
theorem tItC (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : X ≤ 5)
    (hy : Y ≤ 0x24)
    (hn : (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)) &&& 128 = 0)
    (hl : 10 ≤ R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16)) (pc : UInt16)
    (hpc : pc = if X = 0 then 0x8F7C else 0x8F68) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 14 ⟨0x8F68, a, X, Y, s, p⟩ R =
        some (⟨pc, a', X + 255, Y + 255, s, p'⟩,
          upd (upd R (0x133 + X.toUInt16) (R (0x133 + X.toUInt16) + 1)) (0x7D7 + Y.toUInt16)
            (R (0x134 + X.toUInt16) + R (0x7D7 + Y.toUInt16) - 10)) := by
  have x1 := ix_lt 0x134 X (by decide)
  have x2 := ix_m 0x134 X (by decide)
  have x3 := ix_nge 0x134 X (by decide)
  have z1 := ix_lt 0x133 X (by decide)
  have z2 := ix_m 0x133 X (by decide)
  have z3 := ix_nge 0x133 X (by decide)
  have y1 := iy_lt Y hy
  have y2 := iy_m Y hy
  have ne := ne_133 X Y hx hy
  have cx := ctrl133 X
  have c1 := cmp_c_set hl
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F68, g8F69, g8F6A, x1, x2, x3, clc_4]
    nx [g8F6B, clc_4]
    nx [g8F6C, g8F6D, g8F6E, y1, y2, adc_c0, clc_c, clc_4]
    nx [g8F6F, g8F70, adc_n, clc_c, hn, clc_4]
    nx [g8F71, g8F72, adc_c0, clc_c, c1, clc_4]
    nx [g8F73, g8F74, adc_c0, clc_c, c1, clc_4]
    nx [g8F8E, clc_4, sec_4]
    nx [g8F8F, g8F90, cmp_fst, adc_c0, clc_c, sec_c, sbc_fst, clc_4, sec_4]
    nx [g8F91, g8F92, g8F93, z1, z2, z3, rmwBase, cx, inc_fst, clc_4, sec_4]
    nx [g8F94, g8F95, g8F96, clc_4]
    nx [g8F75, g8F76, g8F77, y1, y2, clc_4, ne]
    nx [g8F78, clc_4]
    nx [g8F79, clc_4]
    nx [g8F7A, g8F7B, nzN, dex_n hx, clc_4]
    rw [sub10]
    subst hpc
    try simp only [ite_not]
    rfl
  case f => simp [nz_4, hi, alu_4, clc_4, shift_4, sec_4]


end Smb.Sim.Reader
