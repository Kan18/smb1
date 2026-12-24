import Smb.Sim.Flag.ScoreCode
import Smb.Sim.Timer.Leaf

/-!
# The flag's score path on the pure step model (`nrun`), blocks

`jsr $B855` at `$AF32` (S = `$F9`), the tests to `GiveFPScr` (`$B899`), the store into `DigitModifier`, `jsr AddToScore`
(`$BC27`), `jsr DigitsMathRoutine` (`$8F5F`; the passes are the timer's `tIt`), the erase and `rts`, `jsr
PrintStatusBarNumbers` (`$8F06`, `pbRun`), the leading-zero blank (`$BC39`-`$BC45`), `rts`, `$0E` := 5, to
`FPGfx` (`$B8AC`). Pattern: `Sim/Timer/Run.lean`.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim Smb.Sim.Reader Smb.Sim.Flag

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem fJsrAS (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xAF32, a, X, Y, s, p⟩ R = some (⟨base 0x55 0xB8, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xAF) (stack (s + -1) &&& 2047) 0x34) := by
  fs
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gAF32, gAF33, gAF34]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

/-- `jsr $B855` at `$AF32`, S = `$F9`: `$AF34` pushed at `$1F9`/`$1F8`. -/
theorem fJsrA (prg : Ram) (hf : FS prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xAF32, a, X, Y, 0xF9, p⟩ R =
      some (⟨0xB855, a, X, Y, 0xF7, p⟩, upd (upd R 0x1F9 0xAF) 0x1F8 0x34) := by
  have h := fJsrAS prg hf a X Y 0xF9 p R hi
  have e : (stack 0xF9 &&& 2047) = 0x1F9 ∧ (stack ((0xF9 : UInt8) + -1) &&& 2047) = 0x1F8 ∧
      base 0x55 0xB8 = 0xB855 ∧ (0xF9 : UInt8) + -2 = 0xF7 := by simp only [base, stack]; decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h
  exact h

theorem cmp_self (a p : UInt8) : ((aluFn 6 a a p).2 &&& 2 = 0) = False := by
  rw [cmp_eq]; simp [nz_z]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The tests, `$D4` ≥ `$AA`: `$B855` to `GiveFPScr` `$B899`, `$08` := 5. -/
theorem fTest1 (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h1 : R 0x1B = 0x30) (h2 : R 0x0E = 4) (h3 : R 0x1D = 3) (h4 : 0xAA ≤ R 0xD4) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS 14 ⟨0xB855, a, X, Y, s, p⟩ R = some (⟨0xB899, a', 5, Y, s, p'⟩, upd R 0x08 5) := by
  have c4 := cmp_c_set h4
  fs
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB855, gB856]
    nx [gB857, gB858]
    nx [gB859, gB85A, h1]
    nx [gB85B, gB85C, h1]
    nx [gB85D, gB85E, h1, cmp_self]
    nx [gB85F, gB860, h2]
    nx [gB861, gB862, h2]
    nx [gB863, gB864, h2, cmp_self]
    nx [gB865, gB866, h3]
    nx [gB867, gB868, h3]
    nx [gB869, gB86A, h3, cmp_self]
    nx [gB86B, gB86C]
    nx [gB86D, gB86E, cmp_fst]
    nx [gB86F, gB870, c4]
    rfl
  case f => simp [nz_4, hi, alu_4]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The tests, `$D4` < `$AA` and `$CE` ≥ `$A2`: `$B855` to `GiveFPScr` `$B899`, `$08` := 5. -/
theorem fTest2 (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h1 : R 0x1B = 0x30) (h2 : R 0x0E = 4) (h3 : R 0x1D = 3) (h4 : R 0xD4 < 0xAA) (h5 : 0xA2 ≤ R 0xCE) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS 17 ⟨0xB855, a, X, Y, s, p⟩ R = some (⟨0xB899, a', 5, Y, s, p'⟩, upd R 0x08 5) := by
  have c4 := cmp_c_clr h4
  have c5 := cmp_c_set h5
  fs
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [gB855, gB856]
    nx [gB857, gB858]
    nx [gB859, gB85A, h1]
    nx [gB85B, gB85C, h1]
    nx [gB85D, gB85E, h1, cmp_self]
    nx [gB85F, gB860, h2]
    nx [gB861, gB862, h2]
    nx [gB863, gB864, h2, cmp_self]
    nx [gB865, gB866, h3]
    nx [gB867, gB868, h3]
    nx [gB869, gB86A, h3, cmp_self]
    nx [gB86B, gB86C]
    nx [gB86D, gB86E, cmp_fst]
    nx [gB86F, gB870, c4]
    nx [gB871, gB872]
    nx [gB873, gB874, cmp_fst]
    nx [gB875, gB876, c5]
    rfl
  case f => simp [nz_4, hi, alu_4]

/-- `FlagpoleScoreMods` (`$B84B`) and `FlagpoleScoreDigits` (`$B850`), indices 0-4. -/
def gA (v : UInt8) : UInt8 := if v = 0 then 5 else if v = 1 then 2 else if v = 2 then 8 else if v = 3 then 4 else 1
def gX (v : UInt8) : UInt8 := if v ≤ 1 then 3 else 4

theorem v_cases {v : UInt8} (h : v ≤ 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by revert h; bv_decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `GiveFPScr` to its `jsr`: `ldy $10F`, `lda $B84B,y`, `ldx $B850,y`, `sta $134,x`. -/
theorem fGive (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (v : UInt8)
    (hv : R 0x10F = v) (h4 : v ≤ 4) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS 4 ⟨0xB899, a, X, Y, s, p⟩ R =
        some (⟨0xB8A5, gA v, gX v, v, s, p'⟩, upd R (0x134 + (gX v).toUInt16) (gA v)) := by
  fs
  rcases v_cases h4 with rfl | rfl | rfl | rfl | rfl <;>
  · refine ⟨?p1, ?f, ?r⟩
    case r =>
      nx [gB899, gB89A, gB89B, hv]
      nx [gB89C, gB89D, gB89E, gB84B, gB84C, gB84D, gB84E, gB84F]
      nx [gB89F, gB8A0, gB8A1, gB850, gB851, gB852, gB853, gB854]
      nx [gB8A2, gB8A3, gB8A4]
      rfl
    case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem fJsrBS (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xB8A5, a, X, Y, s, p⟩ R = some (⟨base 0x27 0xBC, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xB8) (stack (s + -1) &&& 2047) 0xA7) := by
  fs
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, operandAddr, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gB8A5, gB8A6, gB8A7]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

/-- `jsr AddToScore` at `$B8A5`, S = `$F7`: `$B8A7` pushed at `$1F7`/`$1F6`. -/
theorem fJsrB (prg : Ram) (hf : FS prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xB8A5, a, X, Y, 0xF7, p⟩ R =
      some (⟨0xBC27, a, X, Y, 0xF5, p⟩, upd (upd R 0x1F7 0xB8) 0x1F6 0xA7) := by
  have h := fJsrBS prg hf a X Y 0xF7 p R hi
  have e : (stack 0xF7 &&& 2047) = 0x1F7 ∧ (stack ((0xF7 : UInt8) + -1) &&& 2047) = 0x1F6 ∧
      base 0x27 0xBC = 0xBC27 ∧ (0xF7 : UInt8) + -2 = 0xF5 := by simp only [base, stack]; decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `AddToScore` to its `jsr`: `ldx $753` (one player: 0), `ldy $BBFA,x` (`$0B`). -/
theorem fAdd (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h : R 0x753 = 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS 2 ⟨0xBC27, a, X, Y, s, p⟩ R = some (⟨0xBC2D, a, 0, 0x0B, s, p'⟩, R) := by
  fs
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [gBC27, gBC28, gBC29, h]
    nx [gBC2A, gBC2B, gBC2C, gBBFA]
    rfl
  case f => simp [nz_4, hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem fJsrCS (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xBC2D, a, X, Y, s, p⟩ R = some (⟨base 0x5F 0x8F, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xBC) (stack (s + -1) &&& 2047) 0x2F) := by
  fs
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, operandAddr, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gBC2D, gBC2E, gBC2F]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

/-- `jsr DigitsMathRoutine` at `$BC2D`, S = `$F5`: `$BC2F` pushed at `$1F5`/`$1F4`. -/
theorem fJsrC (prg : Ram) (hf : FS prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xBC2D, a, X, Y, 0xF5, p⟩ R =
      some (⟨0x8F5F, a, X, Y, 0xF3, p⟩, upd (upd R 0x1F5 0xBC) 0x1F4 0x2F) := by
  have h := fJsrCS prg hf a X Y 0xF5 p R hi
  have e : (stack 0xF5 &&& 2047) = 0x1F5 ∧ (stack ((0xF5 : UInt8) + -1) &&& 2047) = 0x1F4 ∧
      base 0x5F 0x8F = 0x8F5F ∧ (0xF5 : UInt8) + -2 = 0xF3 := by simp only [base, stack]; decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h
  exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `DigitsMathRoutine` with `OperMode` = 0: straight to `EraseDMods`. -/
theorem fDMz (prg : Ram) (hc : TC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h0 : R 0x770 = 0) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 3 ⟨0x8F5F, a, X, Y, s, p⟩ R = some (⟨0x8F7C, a', X, Y, s, p'⟩, R) := by
  tc
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F5F, g8F60, g8F61, h0]
    nx [g8F62, g8F63]
    nx [g8F64, g8F65, cmp_self]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 16000000 in
/-- `EraseDMods` (`$8F7C`) and `rts` to `$BC30` (return bytes `$2F`/`$BC` at `$1F4`/`$1F5`), S = `$F3`. -/
theorem fErase (prg : Ram) (hc : TC prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h4 : R 0x1F4 = 0x2F) (h5 : R 0x1F5 = 0xBC) :
    ∃ a' x' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM 24 ⟨0x8F7C, a, X, Y, 0xF3, p⟩ R = some (⟨0xBC30, a', x', Y, 0xF5, p'⟩, eraseR R) := by
  tc
  refine ⟨?a1, ?x1, ?p1, ?f, ?r⟩
  case r =>
    nx [g8F7C, g8F7D]
    nx [g8F7E, g8F7F]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F80, g8F81, g8F82]
    nx [g8F83]
    nx [g8F84, g8F85, nzN]
    nx [g8F86, h4, h5]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- After `DigitsMathRoutine`: `ldy $753`, `lda $BBFC,y` (`$02`: coins, then the score). -/
theorem fNyb (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h : R 0x753 = 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS 2 ⟨0xBC30, a, X, Y, s, p⟩ R = some (⟨0xBC36, 2, X, 0, s, p'⟩, R) := by
  fs
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [gBC30, gBC31, gBC32, h]
    nx [gBC33, gBC34, gBC35, gBBFC]
    rfl
  case f => simp [nz_4, hi]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem fJsrDS (prg : Ram) (hf : FS prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xBC36, a, X, Y, s, p⟩ R = some (⟨base 0x06 0x8F, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xBC) (stack (s + -1) &&& 2047) 0x38) := by
  fs
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, operandAddr, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, gBC36, gBC37, gBC38]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

/-- `jsr PrintStatusBarNumbers` at `$BC36`, S = `$F5`: `$BC38` pushed at `$1F5`/`$1F4`. -/
theorem fJsrD (prg : Ram) (hf : FS prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inFS 1 ⟨0xBC36, a, X, Y, 0xF5, p⟩ R =
      some (⟨0x8F06, a, X, Y, 0xF3, p⟩, upd (upd R 0x1F5 0xBC) 0x1F4 0x38) := by
  have h := fJsrDS prg hf a X Y 0xF5 p R hi
  have e : (stack 0xF5 &&& 2047) = 0x1F5 ∧ (stack ((0xF5 : UInt8) + -1) &&& 2047) = 0x1F4 ∧
      base 0x06 0x8F = 0x8F06 ∧ (0xF5 : UInt8) + -2 = 0xF3 := by simp only [base, stack]; decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h
  exact h

/-- The leading-zero blank: `$2FB + [$300]` := `$24` if it is 0. -/
def blankR (R : Ram) : Ram :=
  if R (0x2FB + (R 0x300).toUInt16) = 0 then upd R (0x2FB + (R 0x300).toUInt16) 0x24 else R

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- `$BC39` to `FPGfx` `$B8AC`: the blank, `ldx $08`, `rts` (to `$B8A8`, bytes `$A7`/`$B8` at `$1F6`/`$1F7`),
`lda #5`, `sta $0E`. -/
theorem fTail (prg : Ram) (hf : FS prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h6 : R 0x1F6 = 0xA7) (h7 : R 0x1F7 = 0xB8) (h8 : R 0x08 = 5) :
    ∃ n, ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inFS n ⟨0xBC39, a, X, Y, 0xF5, p⟩ R =
        some (⟨0xB8AC, 5, 5, R 0x300, 0xF7, p'⟩, upd (blankR R) 0x0E 5) := by
  have x1 := ix_lt 0x2FB (R 0x300) (by decide)
  have x2 := ix_m 0x2FB (R 0x300) (by decide)
  have x3 := ix_nge 0x2FB (R 0x300) (by decide)
  have n6 : (0x2FB : UInt16) + (R 0x300).toUInt16 ≠ 0x1F6 := by bv_decide
  have n7 : (0x2FB : UInt16) + (R 0x300).toUInt16 ≠ 0x1F7 := by bv_decide
  have n8 : (0x2FB : UInt16) + (R 0x300).toUInt16 ≠ 0x08 := by bv_decide
  have cx : Plan.Mach.isCtrl (0x2FB + (R 0x300).toUInt16) = false := by
    simp only [Plan.Mach.isCtrl]; bv_decide
  fs
  by_cases hz : R (0x2FB + (R 0x300).toUInt16) = 0
  · have eb : blankR R = upd R (0x2FB + (R 0x300).toUInt16) 0x24 := by simp only [blankR]; rw [if_pos hz]
    rw [eb]
    refine ⟨9, ?p1, ?f, ?r⟩
    case r =>
      nx [gBC39, gBC3A, gBC3B]
      nx [gBC3C, gBC3D, gBC3E, x1, x2, x3, hz]
      nx [gBC3F, gBC40, hz]
      nx [gBC41, gBC42]
      nx [gBC43, gBC44, gBC45, x1, x2, x3, cx]
      nx [gBC46, gBC47, n8, n8.symm, h8]
      nx [gBC48, n6, n7, n6.symm, n7.symm, h6, h7]
      nx [gB8A8, gB8A9]
      nx [gB8AA, gB8AB]
      rfl
    case f => simp [nz_4, hi, alu_4]
  · have eb : blankR R = R := by simp only [blankR]; rw [if_neg hz]
    rw [eb]
    refine ⟨7, ?p2, ?f2, ?r2⟩
    case r2 =>
      nx [gBC39, gBC3A, gBC3B]
      nx [gBC3C, gBC3D, gBC3E, x1, x2, x3]
      nx [gBC3F, gBC40, hz]
      nx [gBC46, gBC47, h8]
      nx [gBC48, h6, h7]
      nx [gB8A8, gB8A9]
      nx [gB8AA, gB8AB]
      rfl
    case f2 => simp [nz_4, hi, alu_4]


/-! ## The whole path, `$AF32` to `$B8AC` -/

/-- The six passes for the score (`Y` = `$0B` … `$06`: digits `$7E2` … `$7DD`, modifiers `$139` … `$134`). -/
def fLoopR (R : Ram) : Ram :=
  passA (passA (passA (passA (passA (passA R 0x139 0x7E2 0x138) 0x138 0x7E1 0x137) 0x137 0x7E0 0x136)
    0x136 0x7DF 0x135) 0x135 0x7DE 0x134) 0x134 0x7DD 0x133

theorem fLoop (prg : Ram) (hc : TC prg) (a s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ n, ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inDM n ⟨0x8F68, a, 5, 0x0B, s, p⟩ R = some (⟨0x8F7C, a', 0xFF, 0x05, s, p'⟩, fLoopR R) := by
  obtain ⟨n1, a1, p1, f1, e1⟩ := tIt prg hc a 5 0x0B s p R hi (by decide) (by decide) 0x8F68 (by decide)
    4 0x0A (by decide) (by decide) 0x139 0x7E2 0x138 (by decide) (by decide) (by decide)
  obtain ⟨n2, a2, p2, f2, e2⟩ := tIt prg hc a1 4 0x0A s p1 _ f1 (by decide) (by decide) 0x8F68 (by decide)
    3 0x09 (by decide) (by decide) 0x138 0x7E1 0x137 (by decide) (by decide) (by decide)
  obtain ⟨n3, a3, p3, f3, e3⟩ := tIt prg hc a2 3 0x09 s p2 _ f2 (by decide) (by decide) 0x8F68 (by decide)
    2 0x08 (by decide) (by decide) 0x137 0x7E0 0x136 (by decide) (by decide) (by decide)
  obtain ⟨n4, a4, p4, f4, e4⟩ := tIt prg hc a3 2 0x08 s p3 _ f3 (by decide) (by decide) 0x8F68 (by decide)
    1 0x07 (by decide) (by decide) 0x136 0x7DF 0x135 (by decide) (by decide) (by decide)
  obtain ⟨n5, a5, p5, f5, e5⟩ := tIt prg hc a4 1 0x07 s p4 _ f4 (by decide) (by decide) 0x8F68 (by decide)
    0 0x06 (by decide) (by decide) 0x135 0x7DE 0x134 (by decide) (by decide) (by decide)
  obtain ⟨n6, a6, p6, f6, e6⟩ := tIt prg hc a5 0 0x06 s p5 _ f5 (by decide) (by decide) 0x8F7C (by decide)
    0xFF 0x05 (by decide) (by decide) 0x134 0x7DD 0x133 (by decide) (by decide) (by decide)
  exact ⟨_, a6, p6, f6, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans e4 (nrun_trans e5 e6))))⟩

/-- `DigitsMathRoutine`'s add loop, if `OperMode` ≠ 0. -/
def fsDM (R : Ram) : Ram := if R 0x770 = 0 then R else fLoopR R

/-- The RAM at `jsr DigitsMathRoutine`'s entry. -/
def fsR5 (R : Ram) (v : UInt8) : Ram :=
  upd (upd (upd (upd (upd (upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) (0x134 + (gX v).toUInt16) (gA v))
    0x1F7 0xB8) 0x1F6 0xA7) 0x1F5 0xBC) 0x1F4 0x2F

/-- The RAM at `PrintStatusBarNumbers`' entry. -/
def fsR8 (R : Ram) (v : UInt8) : Ram := upd (upd (eraseR (fsDM (fsR5 R v))) 0x1F5 0xBC) 0x1F4 0x38

/-- The score path's PCs. -/
def inFSA (a : UInt16) : Bool := inFS a || inDM a || inW6 a

theorem fs_lift {D : UInt16 → Bool} (hD : ∀ a, D a = true → inFSA a = true) {prg : Ram} {n : Nat} {r : Regs}
    {ram : Ram} {res : Regs × Ram} (h : nrun prg D n r ram = some res) : nrun prg inFSA n r ram = some res :=
  nrun_mono hD n r ram res h

theorem inFS_A (a : UInt16) (h : inFS a = true) : inFSA a = true := by simp [inFSA, h]
theorem inDM_A (a : UInt16) (h : inDM a = true) : inFSA a = true := by simp [inFSA, h]
theorem inW6_A (a : UInt16) (h : inW6 a = true) : inFSA a = true := by simp [inFSA, h]

theorem fsDM_770 (R : Ram) : fsDM R 0x770 = R 0x770 := by
  unfold fsDM; split
  · rfl
  · unfold fLoopR; simp (disch := decide) only [passA_other]

theorem fsR5_770 (R : Ram) (v : UInt8) (h4 : v ≤ 4) : fsR5 R v 0x770 = R 0x770 := by
  rcases v_cases h4 with rfl | rfl | rfl | rfl | rfl <;> simp [fsR5, upd, gX]

theorem fsDM_cells (R : Ram) (i : UInt16) (h1 : i < 0x133 ∨ 0x139 < i) (h2 : i < 0x7DD ∨ 0x7E2 < i) :
    fsDM R i = R i := by
  have n : ∀ c : UInt16, (0x133 ≤ c ∧ c ≤ 0x139) ∨ (0x7DD ≤ c ∧ c ≤ 0x7E2) → i ≠ c := by
    intro c hc e; subst e
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;>
      first | exact absurd (UInt16.lt_of_lt_of_le h1 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h1) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_lt_of_le h2 a) (UInt16.lt_irrefl _)
            | exact absurd (UInt16.lt_of_le_of_lt b h2) (UInt16.lt_irrefl _)
  unfold fsDM; split
  · rfl
  · unfold fLoopR
    rw [passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)),
      passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)),
      passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide)), passA_other _ _ _ _ _ (n _ (by decide)) (n _ (by decide))]

theorem gX_cases (v : UInt8) : gX v = 3 ∨ gX v = 4 := by unfold gX; split <;> simp

/-- The stack and `$08` at `PrintStatusBarNumbers`' entry. -/
theorem fsR8_vals (R : Ram) (v : UInt8) :
    fsR8 R v 0x1F4 = 0x38 ∧ fsR8 R v 0x1F5 = 0xBC ∧ fsR8 R v 0x1F6 = 0xA7 ∧ fsR8 R v 0x1F7 = 0xB8 ∧
    fsR8 R v 0x1F8 = 0x34 ∧ fsR8 R v 0x1F9 = 0xAF ∧ fsR8 R v 0x08 = 5 ∧ fsR8 R v 0x300 = R 0x300 := by
  have hv : ∀ i : UInt16, i ≠ 0x1F4 → i ≠ 0x1F5 → (i < 0x133 ∨ 0x139 < i) → (i < 0x7DD ∨ 0x7E2 < i) →
      fsR8 R v i = fsR5 R v i := by
    intro i a b c d
    simp only [fsR8, upd, a, b, ite_false]
    rw [eraseR_other _ _ c, fsDM_cells _ _ c d]
  refine ⟨by simp [fsR8, upd], by simp [fsR8, upd], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]; simp [fsR5, upd]
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]; simp [fsR5, upd]
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]
    rcases gX_cases v with e | e <;> simp [fsR5, upd, e]
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]
    rcases gX_cases v with e | e <;> simp [fsR5, upd, e]
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]
    rcases gX_cases v with e | e <;> simp [fsR5, upd, e]
  · rw [hv _ (by decide) (by decide) (by decide) (by decide)]
    rcases gX_cases v with e | e <;> simp [fsR5, upd, e]

theorem w6_keep_low {n s : UInt8} {R R' : Ram} (hw : W6Out n s R R') {b : UInt16} (hb : b.toNat < 0x300)
    (b2 : b ≠ 2) (b3 : b ≠ 3) (bW : b ≠ stkW s) : R' b = R b := by
  unfold W6Out at hw; split at hw
  · exact hw.2.2.2.2 b b2 b3 (ne_of_nat (by simp; omega)) bW (Or.inl (by omega))
  · rw [hw]

theorem fsR5_753 (R : Ram) (v : UInt8) : fsR5 R v 0x753 = R 0x753 := by
  rcases gX_cases v with e | e <;> simp [fsR5, upd, e]

/-- **The score path on `nrun`**: `jsr $B855` at `$AF32` (S = `$F9`) to `FPGfx` `$B8AC` (S = `$F7`, X = 5). -/
theorem fScore (prg : Ram) (hf : FS prg) (hc : TC prg) (hw : WC prg) (a X Y p : UInt8) (R : Ram)
    (hi : p &&& 4 ≠ 0) (h1 : R 0x1B = 0x30) (h2 : R 0x0E = 4) (h3 : R 0x1D = 3)
    (hd : 0xAA ≤ R 0xD4 ∨ (R 0xD4 < 0xAA ∧ 0xA2 ≤ R 0xCE)) (h753 : R 0x753 = 0) (h10F : R 0x10F ≤ 4)
    (ho : (R 0x300).toNat ≤ 0xD0) :
    ∃ N, ∃ p' : UInt8, ∃ R1 R9 : Ram, p' &&& 4 ≠ 0 ∧
      nrun prg inFSA N ⟨0xAF32, a, X, Y, 0xF9, p⟩ R =
        some (⟨0xB8AC, 5, 5, R9 0x300, 0xF7, p'⟩, upd (blankR R9) 0x0E 5) ∧
      W6Out 3 (0xF3 + -2) (pbRam (fsR8 R (R 0x10F)) 2 0xF3) R1 ∧ W6Out 1 0xF3 R1 R9 := by
  have e1 := fJsrA prg hf a X Y p R hi
  have k1 : ∀ i : UInt16, i ≠ 0x1F8 → i ≠ 0x1F9 → upd (upd R 0x1F9 0xAF) 0x1F8 0x34 i = R i := by
    intro i a b; simp [upd, a, b]
  have e2 : ∃ n a' p', p' &&& 4 ≠ 0 ∧ nrun prg inFS n ⟨0xB855, a, X, Y, 0xF7, p⟩
      (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) = some (⟨0xB899, a', 5, Y, 0xF7, p'⟩,
        upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) := by
    rcases hd with hd | ⟨hd, hd'⟩
    · obtain ⟨a', p', f', e⟩ := fTest1 prg hf a X Y 0xF7 p (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) hi
        (by rw [k1 _ (by decide) (by decide)]; exact h1)
        (by rw [k1 _ (by decide) (by decide)]; exact h2) (by rw [k1 _ (by decide) (by decide)]; exact h3)
        (by rw [k1 _ (by decide) (by decide)]; exact hd)
      exact ⟨_, a', p', f', e⟩
    · obtain ⟨a', p', f', e⟩ := fTest2 prg hf a X Y 0xF7 p (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) hi
        (by rw [k1 _ (by decide) (by decide)]; exact h1)
        (by rw [k1 _ (by decide) (by decide)]; exact h2) (by rw [k1 _ (by decide) (by decide)]; exact h3)
        (by rw [k1 _ (by decide) (by decide)]; exact hd) (by rw [k1 _ (by decide) (by decide)]; exact hd')
      exact ⟨_, a', p', f', e⟩
  obtain ⟨n2, a2, p2, f2, e2⟩ := e2
  obtain ⟨p3, f3, e3⟩ := fGive prg hf a2 5 Y 0xF7 p2 (upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) f2
    (R 0x10F) (by simp only [upd]; simp) h10F
  have e4 := fJsrB prg hf (gA (R 0x10F)) (gX (R 0x10F)) (R 0x10F) p3
    (upd (upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) (0x134 + (gX (R 0x10F)).toUInt16) (gA (R 0x10F))) f3
  obtain ⟨p5, f5, e5⟩ := fAdd prg hf (gA (R 0x10F)) (gX (R 0x10F)) (R 0x10F) 0xF5 p3
    (upd (upd (upd (upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) (0x134 + (gX (R 0x10F)).toUInt16)
      (gA (R 0x10F))) 0x1F7 0xB8) 0x1F6 0xA7) f3
    (by rcases gX_cases (R 0x10F) with e | e <;> simp [upd, e, h753])
  have e6 := fJsrC prg hf (gA (R 0x10F)) 0 0x0B p5
    (upd (upd (upd (upd (upd (upd R 0x1F9 0xAF) 0x1F8 0x34) 0x08 5) (0x134 + (gX (R 0x10F)).toUInt16)
      (gA (R 0x10F))) 0x1F7 0xB8) 0x1F6 0xA7) f5
  have e7 : ∃ n a' x' y' p', p' &&& 4 ≠ 0 ∧ nrun prg inDM n ⟨0x8F5F, gA (R 0x10F), 0, 0x0B, 0xF3, p5⟩
      (fsR5 R (R 0x10F)) = some (⟨0x8F7C, a', x', y', 0xF3, p'⟩, fsDM (fsR5 R (R 0x10F))) := by
    by_cases h0 : R 0x770 = 0
    · have h0' : fsR5 R (R 0x10F) 0x770 = 0 := by rw [fsR5_770 _ _ h10F]; exact h0
      obtain ⟨a', p', f', e⟩ := fDMz prg hc (gA (R 0x10F)) 0 0x0B 0xF3 p5 _ f5 h0'
      have : fsDM (fsR5 R (R 0x10F)) = fsR5 R (R 0x10F) := by unfold fsDM; rw [if_pos h0']
      exact ⟨_, a', 0, 0x0B, p', f', by rw [this]; exact e⟩
    · have h0' : fsR5 R (R 0x10F) 0x770 ≠ 0 := by rw [fsR5_770 _ _ h10F]; exact h0
      obtain ⟨a', p', f', e⟩ := tDM0 prg hc (gA (R 0x10F)) 0 0x0B 0xF3 p5 _ f5 h0'
      obtain ⟨n', a'', p'', f'', e'⟩ := fLoop prg hc a' 0xF3 p' (fsR5 R (R 0x10F)) f'
      have : fsDM (fsR5 R (R 0x10F)) = fLoopR (fsR5 R (R 0x10F)) := by unfold fsDM; rw [if_neg h0']
      exact ⟨_, a'', 0xFF, 0x05, p'', f'', by rw [this]; exact nrun_trans e e'⟩
  obtain ⟨n7, a7, x7, y7, p7, f7, e7⟩ := e7
  obtain ⟨a8, x8, p8, f8, e8⟩ := fErase prg hc a7 x7 y7 p7 (fsDM (fsR5 R (R 0x10F))) f7
    (by rw [fsDM_cells _ _ (by decide) (by decide)]; simp [fsR5, upd])
    (by rw [fsDM_cells _ _ (by decide) (by decide)]; simp [fsR5, upd])
  obtain ⟨p9, f9, e9⟩ := fNyb prg hf a8 x8 y7 0xF5 p8 (eraseR (fsDM (fsR5 R (R 0x10F)))) f8
    (by rw [eraseR_other _ _ (by decide), fsDM_cells _ _ (by decide) (by decide), fsR5_753]; exact h753)
  have e10 := fJsrD prg hf 2 x8 0 p9 (eraseR (fsDM (fsR5 R (R 0x10F)))) f9
  have v8 := fsR8_vals R (R 0x10F)
  obtain ⟨N11, a11, x11, y11, p11, R1, R9, f11, e11, hw1, hw2⟩ := pbRun prg hw 2 x8 0 0xF3 p9
    (fsR8 R (R 0x10F)) f9 (by rw [v8.2.2.2.2.2.2.2]; exact ho) 0x38 0xBC
    (by rw [show stkR 0xF3 1 = 0x1F4 by decide]; exact v8.1)
    (by rw [show stkR 0xF3 2 = 0x1F5 by decide]; exact v8.2.1) (by decide) (by decide)
  have pc11 : ((0x38 : UInt8).toUInt16 ||| (0xBC : UInt8).toUInt16 <<< 8) + 1 = 0xBC39 := by decide
  have s11 : (0xF3 : UInt8) + 2 = 0xF5 := by decide
  rw [pc11, s11] at e11
  have sel1 : (((2 : UInt8) + 1) &&& 15) = 3 := by decide
  have sel2 : (((2 : UInt8) >>> 1 >>> 1 >>> 1 >>> 1 + 1) &&& 15) = 1 := by decide
  rw [sel1] at hw1
  rw [sel2] at hw2
  have r9 : ∀ b : UInt16, b.toNat < 0x300 → b ≠ 0 → b ≠ 2 → b ≠ 3 → b ≠ 0x1F1 → b ≠ 0x1F2 → b ≠ 0x1F3 →
      R9 b = fsR8 R (R 0x10F) b := by
    intro b hb b0 b2 b3 w1 w2 w3
    rw [w6_keep_low hw2 hb b2 b3 (by rw [show stkW 0xF3 = 0x1F3 by decide]; exact w3),
      w6_keep_low hw1 hb b2 b3 (by rw [show stkW (0xF3 + -2) = 0x1F1 by decide]; exact w1),
      pbRam_other b0 (by rw [show stkW 0xF3 = 0x1F3 by decide]; exact w3)
        (by rw [show stkW (0xF3 + -1) = 0x1F2 by decide]; exact w2)]
  obtain ⟨n12, p12, f12, e12⟩ := fTail prg hf a11 x11 y11 p11 R9 f11
    (by rw [r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v8.2.2.1)
    (by rw [r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact v8.2.2.2.1)
    (by rw [r9 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact v8.2.2.2.2.2.2.1)
  exact ⟨_, p12, R1, R9, f12, nrun_trans (fs_lift inFS_A e1) (nrun_trans (fs_lift inFS_A e2) (nrun_trans (fs_lift inFS_A e3)
    (nrun_trans (fs_lift inFS_A e4) (nrun_trans (fs_lift inFS_A e5) (nrun_trans (fs_lift inFS_A e6)
    (nrun_trans (fs_lift inDM_A e7) (nrun_trans (fs_lift inDM_A e8) (nrun_trans (fs_lift inFS_A e9)
    (nrun_trans (fs_lift inFS_A e10) (nrun_trans (fs_lift inW6_A e11) (fs_lift inFS_A e12))))))))))), hw1, hw2⟩

end Smb.Sim.Reader
