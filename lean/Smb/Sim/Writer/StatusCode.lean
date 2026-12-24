import Smb.Sim.Reader.Record

/-!
# W6 (`OutputNumbers` / `PrintStatusBarNumbers`): code facts and instruction blocks
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

/-- Code bytes `$8EF4`-`$8F5E` in a ROM image `prg` (indexed like `Plain.prg`). -/
def WC (prg : Ram) : Prop :=
  prg 0x0EF4 = 0xF0 ∧ prg 0x0EF5 = 0x06 ∧ prg 0x0EF6 = 0x62 ∧ prg 0x0EF7 = 0x06 ∧ prg 0x0EF8 = 0x62 ∧ prg 0x0EF9 = 0x06 ∧ prg 0x0EFA = 0x6D ∧ prg 0x0EFB = 0x02 ∧ prg 0x0EFC = 0x6D ∧ prg 0x0EFD = 0x02 ∧ prg 0x0EFE = 0x7A ∧ prg 0x0EFF = 0x03 ∧ prg 0x0F00 = 0x06 ∧ prg 0x0F01 = 0x0C ∧ prg 0x0F02 = 0x12 ∧ prg 0x0F03 = 0x18 ∧ prg 0x0F04 = 0x1E ∧ prg 0x0F05 = 0x24 ∧ prg 0x0F06 = 0x85 ∧ prg 0x0F07 = 0x00 ∧ prg 0x0F08 = 0x20 ∧ prg 0x0F09 = 0x11 ∧ prg 0x0F0A = 0x8F ∧ prg 0x0F0B = 0xA5 ∧ prg 0x0F0C = 0x00 ∧ prg 0x0F0D = 0x4A ∧ prg 0x0F0E = 0x4A ∧ prg 0x0F0F = 0x4A ∧ prg 0x0F10 = 0x4A ∧ prg 0x0F11 = 0x18 ∧ prg 0x0F12 = 0x69 ∧ prg 0x0F13 = 0x01 ∧ prg 0x0F14 = 0x29 ∧ prg 0x0F15 = 0x0F ∧ prg 0x0F16 = 0xC9 ∧ prg 0x0F17 = 0x06 ∧ prg 0x0F18 = 0xB0 ∧ prg 0x0F19 = 0x44 ∧ prg 0x0F1A = 0x48 ∧ prg 0x0F1B = 0x0A ∧ prg 0x0F1C = 0xA8 ∧ prg 0x0F1D = 0xAE ∧ prg 0x0F1E = 0x00 ∧ prg 0x0F1F = 0x03 ∧ prg 0x0F20 = 0xA9 ∧ prg 0x0F21 = 0x20 ∧ prg 0x0F22 = 0xC0 ∧ prg 0x0F23 = 0x00 ∧ prg 0x0F24 = 0xD0 ∧ prg 0x0F25 = 0x02 ∧ prg 0x0F26 = 0xA9 ∧ prg 0x0F27 = 0x22 ∧ prg 0x0F28 = 0x9D ∧ prg 0x0F29 = 0x01 ∧ prg 0x0F2A = 0x03 ∧ prg 0x0F2B = 0xB9 ∧ prg 0x0F2C = 0xF4 ∧ prg 0x0F2D = 0x8E ∧ prg 0x0F2E = 0x9D ∧ prg 0x0F2F = 0x02 ∧ prg 0x0F30 = 0x03 ∧ prg 0x0F31 = 0xB9 ∧ prg 0x0F32 = 0xF5 ∧ prg 0x0F33 = 0x8E ∧ prg 0x0F34 = 0x9D ∧ prg 0x0F35 = 0x03 ∧ prg 0x0F36 = 0x03 ∧ prg 0x0F37 = 0x85 ∧ prg 0x0F38 = 0x03 ∧ prg 0x0F39 = 0x86 ∧ prg 0x0F3A = 0x02 ∧ prg 0x0F3B = 0x68 ∧ prg 0x0F3C = 0xAA ∧ prg 0x0F3D = 0xBD ∧ prg 0x0F3E = 0x00 ∧ prg 0x0F3F = 0x8F ∧ prg 0x0F40 = 0x38 ∧ prg 0x0F41 = 0xF9 ∧ prg 0x0F42 = 0xF5 ∧ prg 0x0F43 = 0x8E ∧ prg 0x0F44 = 0xA8 ∧ prg 0x0F45 = 0xA6 ∧ prg 0x0F46 = 0x02 ∧ prg 0x0F47 = 0xB9 ∧ prg 0x0F48 = 0xD7 ∧ prg 0x0F49 = 0x07 ∧ prg 0x0F4A = 0x9D ∧ prg 0x0F4B = 0x04 ∧ prg 0x0F4C = 0x03 ∧ prg 0x0F4D = 0xE8 ∧ prg 0x0F4E = 0xC8 ∧ prg 0x0F4F = 0xC6 ∧ prg 0x0F50 = 0x03 ∧ prg 0x0F51 = 0xD0 ∧ prg 0x0F52 = 0xF4 ∧ prg 0x0F53 = 0xA9 ∧ prg 0x0F54 = 0x00 ∧ prg 0x0F55 = 0x9D ∧ prg 0x0F56 = 0x04 ∧ prg 0x0F57 = 0x03 ∧ prg 0x0F58 = 0xE8 ∧ prg 0x0F59 = 0xE8 ∧ prg 0x0F5A = 0xE8 ∧ prg 0x0F5B = 0x8E ∧ prg 0x0F5C = 0x00 ∧ prg 0x0F5D = 0x03 ∧ prg 0x0F5E = 0x60

def WCBytes : List (UInt16 × UInt8) := [(0x8EF4, 0xF0), (0x8EF5, 0x06), (0x8EF6, 0x62), (0x8EF7, 0x06), (0x8EF8, 0x62), (0x8EF9, 0x06), (0x8EFA, 0x6D), (0x8EFB, 0x02), (0x8EFC, 0x6D), (0x8EFD, 0x02), (0x8EFE, 0x7A), (0x8EFF, 0x03), (0x8F00, 0x06), (0x8F01, 0x0C), (0x8F02, 0x12), (0x8F03, 0x18), (0x8F04, 0x1E), (0x8F05, 0x24), (0x8F06, 0x85), (0x8F07, 0x00), (0x8F08, 0x20), (0x8F09, 0x11), (0x8F0A, 0x8F), (0x8F0B, 0xA5), (0x8F0C, 0x00), (0x8F0D, 0x4A), (0x8F0E, 0x4A), (0x8F0F, 0x4A), (0x8F10, 0x4A), (0x8F11, 0x18), (0x8F12, 0x69), (0x8F13, 0x01), (0x8F14, 0x29), (0x8F15, 0x0F), (0x8F16, 0xC9), (0x8F17, 0x06), (0x8F18, 0xB0), (0x8F19, 0x44), (0x8F1A, 0x48), (0x8F1B, 0x0A), (0x8F1C, 0xA8), (0x8F1D, 0xAE), (0x8F1E, 0x00), (0x8F1F, 0x03), (0x8F20, 0xA9), (0x8F21, 0x20), (0x8F22, 0xC0), (0x8F23, 0x00), (0x8F24, 0xD0), (0x8F25, 0x02), (0x8F26, 0xA9), (0x8F27, 0x22), (0x8F28, 0x9D), (0x8F29, 0x01), (0x8F2A, 0x03), (0x8F2B, 0xB9), (0x8F2C, 0xF4), (0x8F2D, 0x8E), (0x8F2E, 0x9D), (0x8F2F, 0x02), (0x8F30, 0x03), (0x8F31, 0xB9), (0x8F32, 0xF5), (0x8F33, 0x8E), (0x8F34, 0x9D), (0x8F35, 0x03), (0x8F36, 0x03), (0x8F37, 0x85), (0x8F38, 0x03), (0x8F39, 0x86), (0x8F3A, 0x02), (0x8F3B, 0x68), (0x8F3C, 0xAA), (0x8F3D, 0xBD), (0x8F3E, 0x00), (0x8F3F, 0x8F), (0x8F40, 0x38), (0x8F41, 0xF9), (0x8F42, 0xF5), (0x8F43, 0x8E), (0x8F44, 0xA8), (0x8F45, 0xA6), (0x8F46, 0x02), (0x8F47, 0xB9), (0x8F48, 0xD7), (0x8F49, 0x07), (0x8F4A, 0x9D), (0x8F4B, 0x04), (0x8F4C, 0x03), (0x8F4D, 0xE8), (0x8F4E, 0xC8), (0x8F4F, 0xC6), (0x8F50, 0x03), (0x8F51, 0xD0), (0x8F52, 0xF4), (0x8F53, 0xA9), (0x8F54, 0x00), (0x8F55, 0x9D), (0x8F56, 0x04), (0x8F57, 0x03), (0x8F58, 0xE8), (0x8F59, 0xE8), (0x8F5A, 0xE8), (0x8F5B, 0x8E), (0x8F5C, 0x00), (0x8F5D, 0x03), (0x8F5E, 0x60)]

theorem romB_WC : WCBytes.all (fun q => romB q.1 == q.2) = true := by native_decide

theorem WC_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : WC prg := by
  have hb := romB_WC
  simp only [WCBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106⟩ := hb
  exact ⟨(h 0x8EF4 (by decide)).trans r0,
    (h 0x8EF5 (by decide)).trans r1,
    (h 0x8EF6 (by decide)).trans r2,
    (h 0x8EF7 (by decide)).trans r3,
    (h 0x8EF8 (by decide)).trans r4,
    (h 0x8EF9 (by decide)).trans r5,
    (h 0x8EFA (by decide)).trans r6,
    (h 0x8EFB (by decide)).trans r7,
    (h 0x8EFC (by decide)).trans r8,
    (h 0x8EFD (by decide)).trans r9,
    (h 0x8EFE (by decide)).trans r10,
    (h 0x8EFF (by decide)).trans r11,
    (h 0x8F00 (by decide)).trans r12,
    (h 0x8F01 (by decide)).trans r13,
    (h 0x8F02 (by decide)).trans r14,
    (h 0x8F03 (by decide)).trans r15,
    (h 0x8F04 (by decide)).trans r16,
    (h 0x8F05 (by decide)).trans r17,
    (h 0x8F06 (by decide)).trans r18,
    (h 0x8F07 (by decide)).trans r19,
    (h 0x8F08 (by decide)).trans r20,
    (h 0x8F09 (by decide)).trans r21,
    (h 0x8F0A (by decide)).trans r22,
    (h 0x8F0B (by decide)).trans r23,
    (h 0x8F0C (by decide)).trans r24,
    (h 0x8F0D (by decide)).trans r25,
    (h 0x8F0E (by decide)).trans r26,
    (h 0x8F0F (by decide)).trans r27,
    (h 0x8F10 (by decide)).trans r28,
    (h 0x8F11 (by decide)).trans r29,
    (h 0x8F12 (by decide)).trans r30,
    (h 0x8F13 (by decide)).trans r31,
    (h 0x8F14 (by decide)).trans r32,
    (h 0x8F15 (by decide)).trans r33,
    (h 0x8F16 (by decide)).trans r34,
    (h 0x8F17 (by decide)).trans r35,
    (h 0x8F18 (by decide)).trans r36,
    (h 0x8F19 (by decide)).trans r37,
    (h 0x8F1A (by decide)).trans r38,
    (h 0x8F1B (by decide)).trans r39,
    (h 0x8F1C (by decide)).trans r40,
    (h 0x8F1D (by decide)).trans r41,
    (h 0x8F1E (by decide)).trans r42,
    (h 0x8F1F (by decide)).trans r43,
    (h 0x8F20 (by decide)).trans r44,
    (h 0x8F21 (by decide)).trans r45,
    (h 0x8F22 (by decide)).trans r46,
    (h 0x8F23 (by decide)).trans r47,
    (h 0x8F24 (by decide)).trans r48,
    (h 0x8F25 (by decide)).trans r49,
    (h 0x8F26 (by decide)).trans r50,
    (h 0x8F27 (by decide)).trans r51,
    (h 0x8F28 (by decide)).trans r52,
    (h 0x8F29 (by decide)).trans r53,
    (h 0x8F2A (by decide)).trans r54,
    (h 0x8F2B (by decide)).trans r55,
    (h 0x8F2C (by decide)).trans r56,
    (h 0x8F2D (by decide)).trans r57,
    (h 0x8F2E (by decide)).trans r58,
    (h 0x8F2F (by decide)).trans r59,
    (h 0x8F30 (by decide)).trans r60,
    (h 0x8F31 (by decide)).trans r61,
    (h 0x8F32 (by decide)).trans r62,
    (h 0x8F33 (by decide)).trans r63,
    (h 0x8F34 (by decide)).trans r64,
    (h 0x8F35 (by decide)).trans r65,
    (h 0x8F36 (by decide)).trans r66,
    (h 0x8F37 (by decide)).trans r67,
    (h 0x8F38 (by decide)).trans r68,
    (h 0x8F39 (by decide)).trans r69,
    (h 0x8F3A (by decide)).trans r70,
    (h 0x8F3B (by decide)).trans r71,
    (h 0x8F3C (by decide)).trans r72,
    (h 0x8F3D (by decide)).trans r73,
    (h 0x8F3E (by decide)).trans r74,
    (h 0x8F3F (by decide)).trans r75,
    (h 0x8F40 (by decide)).trans r76,
    (h 0x8F41 (by decide)).trans r77,
    (h 0x8F42 (by decide)).trans r78,
    (h 0x8F43 (by decide)).trans r79,
    (h 0x8F44 (by decide)).trans r80,
    (h 0x8F45 (by decide)).trans r81,
    (h 0x8F46 (by decide)).trans r82,
    (h 0x8F47 (by decide)).trans r83,
    (h 0x8F48 (by decide)).trans r84,
    (h 0x8F49 (by decide)).trans r85,
    (h 0x8F4A (by decide)).trans r86,
    (h 0x8F4B (by decide)).trans r87,
    (h 0x8F4C (by decide)).trans r88,
    (h 0x8F4D (by decide)).trans r89,
    (h 0x8F4E (by decide)).trans r90,
    (h 0x8F4F (by decide)).trans r91,
    (h 0x8F50 (by decide)).trans r92,
    (h 0x8F51 (by decide)).trans r93,
    (h 0x8F52 (by decide)).trans r94,
    (h 0x8F53 (by decide)).trans r95,
    (h 0x8F54 (by decide)).trans r96,
    (h 0x8F55 (by decide)).trans r97,
    (h 0x8F56 (by decide)).trans r98,
    (h 0x8F57 (by decide)).trans r99,
    (h 0x8F58 (by decide)).trans r100,
    (h 0x8F59 (by decide)).trans r101,
    (h 0x8F5A (by decide)).trans r102,
    (h 0x8F5B (by decide)).trans r103,
    (h 0x8F5C (by decide)).trans r104,
    (h 0x8F5D (by decide)).trans r105,
    (h 0x8F5E (by decide)).trans r106⟩

set_option hygiene false in
macro "wc" : tactic => `(tactic| (simp only [WC] at hc; obtain ⟨w8EF4, w8EF5, w8EF6, w8EF7, w8EF8, w8EF9, w8EFA, w8EFB, w8EFC, w8EFD, w8EFE, w8EFF, w8F00, w8F01, w8F02, w8F03, w8F04, w8F05, w8F06, w8F07, w8F08, w8F09, w8F0A, w8F0B, w8F0C, w8F0D, w8F0E, w8F0F, w8F10, w8F11, w8F12, w8F13, w8F14, w8F15, w8F16, w8F17, w8F18, w8F19, w8F1A, w8F1B, w8F1C, w8F1D, w8F1E, w8F1F, w8F20, w8F21, w8F22, w8F23, w8F24, w8F25, w8F26, w8F27, w8F28, w8F29, w8F2A, w8F2B, w8F2C, w8F2D, w8F2E, w8F2F, w8F30, w8F31, w8F32, w8F33, w8F34, w8F35, w8F36, w8F37, w8F38, w8F39, w8F3A, w8F3B, w8F3C, w8F3D, w8F3E, w8F3F, w8F40, w8F41, w8F42, w8F43, w8F44, w8F45, w8F46, w8F47, w8F48, w8F49, w8F4A, w8F4B, w8F4C, w8F4D, w8F4E, w8F4F, w8F50, w8F51, w8F52, w8F53, w8F54, w8F55, w8F56, w8F57, w8F58, w8F59, w8F5A, w8F5B, w8F5C, w8F5D, w8F5E⟩ := hc))

set_option hygiene false in
/-- `nx`, closing a leftover flag conjunct from a hypothesis. -/
macro "nxh" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, relTarget, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, upd_same, shift_4, alu_4, shift0_fst,
      shift1_fst, shift0_c, shift1_c, alu0_fst, alu1_fst, alu0_c, alu1_c, nz_c, nz_z, nz_4, or1_4, stack, upd_other, $ls,*]
    try exact ⟨by assumption, rfl, rfl⟩))

theorem ix_lt (c : UInt16) (x : UInt8) (h : c ≤ 0x700) : c + x.toUInt16 < 8192 := by bv_decide
theorem ix_m (c : UInt16) (x : UInt8) (h : c ≤ 0x700) : c + x.toUInt16 &&& 2047 = c + x.toUInt16 := by bv_decide
theorem ix_nge (c : UInt16) (x : UInt8) (h : c ≤ 0x700) : ¬ (8192 : UInt16) ≤ c + x.toUInt16 := by bv_decide

theorem iy_lt (y : UInt8) (h : y ≤ 0x24) : (0x7D7 : UInt16) + y.toUInt16 < 8192 := by bv_decide
theorem iy_m (y : UInt8) (h : y ≤ 0x24) : (0x7D7 : UInt16) + y.toUInt16 &&& 2047 = 0x7D7 + y.toUInt16 := by bv_decide

def inW6 (a : UInt16) : Bool := 0x8F06 ≤ a && a ≤ 0x8F5E

theorem shift5 (v p : UInt8) : shiftFn 5 v p = (v - 1, nz p (v - 1)) := rfl

theorem neg1 (v : UInt8) : v + -1 = v - 1 := by bv_decide

theorem ne3 (X : UInt8) : (3 : UInt16) ≠ 772 + X.toUInt16 := by bv_decide

set_option maxHeartbeats 4000000 in
/-- One pass of the digit loop `$8F47`-`$8F51`. -/
theorem iterW (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hy : Y ≤ 0x24)
    (pc : UInt16) (hpc : pc = if R 3 - 1 = 0 then 0x8F53 else 0x8F47) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 6 ⟨0x8F47, a, X, Y, s, p⟩ R =
        some (⟨pc, R (0x7D7 + Y.toUInt16), X + 1, Y + 1, s, p'⟩,
          upd (upd R (772 + X.toUInt16) (R (0x7D7 + Y.toUInt16))) 3 (R 3 - 1)) := by
  have x1 := ix_lt 772 X (by decide)
  have x2 := ix_m 772 X (by decide)
  have x3 := ix_nge 772 X (by decide)
  have y1 := iy_lt Y hy
  have y2 := iy_m Y hy
  have n3 := ne3 X
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F47, w8F48, w8F49, y1, y2]
    nx [w8F4A, w8F4B, w8F4C, x1, x2, x3]
    nx [w8F4D]
    nx [w8F4E]
    nx [w8F4F, w8F50, shift5, n3]
    nx [w8F51, w8F52, n3]
    subst hpc
    simp only [neg1]
    rfl
  case f => simp [nz_4, hi]

theorem cmp_eq (a m p : UInt8) : aluFn 6 a m p = (a, nz (if a ≥ m then p ||| 1 else p &&& ~~~1) (a - m)) := rfl
theorem c_or1 (p : UInt8) : (p ||| 1) &&& 1 = 1 := by bv_decide
theorem c_clr (p : UInt8) : (p &&& ~~~(1 : UInt8)) &&& 1 = 0 := by bv_decide
theorem sbc_fst (a m p : UInt8) (h : p &&& 1 = 1) : (aluFn 7 a m p).1 = a - m := by
  simp only [aluFn, CPU.FC]; revert h; bv_decide

theorem or_fc_4 (v : UInt8) : (v ||| CPU.FC) &&& 4 = v &&& 4 := by simp only [CPU.FC]; bv_decide
theorem neg1_1 (v : UInt8) : v + -1 + 1 = v := by bv_decide
theorem ne_stk (c : UInt16) (s : UInt8) (h : 0x200 ≤ c ∧ c < 0x800) : c ≠ (256 ||| s.toUInt16) &&& 2047 := by
  bv_decide
theorem ne_stk' (c : UInt16) (s : UInt8) (h : 0x200 ≤ c ∧ c < 0x800) : (256 ||| s.toUInt16) &&& 2047 ≠ c := by
  bv_decide

/-- `cmp #6`, `bcs`: a selector below 6 goes on to `$8F1A`. -/
theorem b0lo (prg : Ram) (hc : WC prg) (n X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hn : n < 6) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 2 ⟨0x8F16, n, X, Y, s, p⟩ R = some (⟨0x8F1A, n, X, Y, s, p'⟩, R) := by
  have hn' : ¬ n ≥ 6 := by intro h; revert hn h; bv_decide
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F16, w8F17, cmp_eq, c_clr, nz_c, hn']
    nx [w8F18, w8F19, c_clr]
    rfl
  case f => simp [nz_4, hi]

/-- `cmp #6`, `bcs`: a selector of 6 or more goes to the `rts` at `$8F5E`. -/
theorem b0hi (prg : Ram) (hc : WC prg) (n X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hn : 6 ≤ n) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 2 ⟨0x8F16, n, X, Y, s, p⟩ R = some (⟨0x8F5E, n, X, Y, s, p'⟩, R) := by
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F16, w8F17, cmp_eq, c_or1, nz_c, hn]
    nx [w8F18, w8F19, c_or1]
    rfl
  case f => simp [nz_4, hi, or1_4]

theorem rom_ix (c : UInt16) (y : UInt8) (h : 0x8000 ≤ c ∧ c ≤ 0xFE00) : ¬ c + y.toUInt16 < 8192 := by bv_decide

set_option maxHeartbeats 4000000 in
/-- `pha`, `asl`, `tay`, `ldx $0300`, `lda #$20`. -/
theorem b1 (prg : Ram) (hc : WC prg) (n X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 5 ⟨0x8F1A, n, X, Y, s, p⟩ R =
        some (⟨0x8F22, 0x20, R 0x300, n <<< 1, s + -1, p'⟩, upd R ((256 ||| s.toUInt16) &&& 2047) n) := by
  have s3 := ne_stk 768 s (by decide)
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F1A]
    nx [w8F1B]
    nx [w8F1C]
    nx [w8F1D, w8F1E, w8F1F, s3]
    nx [w8F20, w8F21]
    rfl
  case f => simp [nz_4, hi, shift_4]

set_option maxHeartbeats 4000000 in
/-- The header: `sta $0301,x`, `lda $8EF4,y`, `sta $0302,x`, `lda $8EF5,y`, `sta $0303,x`. -/
theorem b3 (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 5 ⟨0x8F28, a, X, Y, s, p⟩ R =
        some (⟨0x8F37, prg (0x8EF5 + Y.toUInt16 &&& 32767), X, Y, s, p'⟩,
          upd (upd (upd R (769 + X.toUInt16) a) (770 + X.toUInt16) (prg (0x8EF4 + Y.toUInt16 &&& 32767)))
            (771 + X.toUInt16) (prg (0x8EF5 + Y.toUInt16 &&& 32767))) := by
  have o1 := ix_lt 769 X (by decide)
  have o2 := ix_m 769 X (by decide)
  have o3 := ix_nge 769 X (by decide)
  have o4 := ix_lt 770 X (by decide)
  have o5 := ix_m 770 X (by decide)
  have o6 := ix_nge 770 X (by decide)
  have o7 := ix_lt 771 X (by decide)
  have o8 := ix_m 771 X (by decide)
  have o9 := ix_nge 771 X (by decide)
  have t1 := rom_ix 0x8EF4 Y (by decide)
  have t2 := rom_ix 0x8EF5 Y (by decide)
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F28, w8F29, w8F2A, o1, o2, o3]
    nx [w8F2B, w8F2C, w8F2D, t1]
    nx [w8F2E, w8F2F, w8F30, o4, o5, o6]
    nx [w8F31, w8F32, w8F33, t2]
    nx [w8F34, w8F35, w8F36, o7, o8, o9]
    rfl
  case f => simp [nz_4, hi]

theorem stk_ne_lo (c : UInt16) (s : UInt8) (h : c < 0x100) : (256 ||| s.toUInt16) &&& 2047 ≠ c := by bv_decide
theorem adc_c0 (a m q : UInt8) (h : q &&& 1 = 0) : (aluFn 3 a m q).1 = a + m := by
  simp only [aluFn, CPU.FC]; revert h; bv_decide

set_option maxHeartbeats 4000000 in
/-- `clc`, `adc #1`, `and #$0F`: the selector. -/
theorem bP11 (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 3 ⟨0x8F11, a, X, Y, s, p⟩ R = some (⟨0x8F16, (a + 1) &&& 15, X, Y, s, p'⟩, R) := by
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F11]
    nx [w8F12, w8F13, adc_c0, c_clr]
    nx [w8F14, w8F15]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxHeartbeats 4000000 in
/-- `lda $00`, `lsr` ×4: the second selector's digit. -/
theorem bMid (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 5 ⟨0x8F0B, a, X, Y, s, p⟩ R = some (⟨0x8F11, R 0 >>> 1 >>> 1 >>> 1 >>> 1, X, Y, s, p'⟩, R) := by
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F0B, w8F0C]
    nx [w8F0D]
    nx [w8F0E]
    nx [w8F0F]
    nx [w8F10]
    rfl
  case f => simp [nz_4, hi, shift_4]


set_option maxHeartbeats 4000000 in
/-- `cpy #0`, `bne`: `$22` for selector 0. -/
theorem b2z (prg : Ram) (hc : WC prg) (a X s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 3 ⟨0x8F22, a, X, 0, s, p⟩ R = some (⟨0x8F28, 0x22, X, 0, s, p'⟩, R) := by
  have hfc : ¬ (p ||| CPU.FC) &&& 4 = 0 := by rw [or_fc_4]; exact hi
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nxh [w8F22, w8F23]
    nxh [w8F24, w8F25]
    nxh [w8F26, w8F27]
    rfl
  case f => simp [nz_4, hfc]

set_option maxHeartbeats 4000000 in
/-- `cpy #0`, `bne`: `$20` kept for the others. -/
theorem b2nz (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hy : Y ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 2 ⟨0x8F22, a, X, Y, s, p⟩ R = some (⟨0x8F28, a, X, Y, s, p'⟩, R) := by
  have hfc : ¬ (p ||| CPU.FC) &&& 4 = 0 := by rw [or_fc_4]; exact hi
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nxh [w8F22, w8F23]
    nxh [w8F24, w8F25, hy]
    rfl
  case f => simp [nz_4, hfc]

theorem stk1_ne (c : UInt16) (s : UInt8) (h : c < 0x100) : (256 ||| (s.toUInt16 + 1) % 256) &&& 2047 ≠ c := by
  bv_decide
theorem stk1_lt (s : UInt8) : (256 ||| (s.toUInt16 + 1) % 256) < 8192 := by bv_decide
theorem stk2_lt (s : UInt8) : (256 ||| (s.toUInt16 + 2) % 256) < 8192 := by bv_decide

set_option maxHeartbeats 4000000 in
/-- `sta $03`, `stx $02`, `pla`, `tax`, `lda $8F00,x`, `sec`, `sbc $8EF5,y`, `tay`, `ldx $02`. -/
theorem b4 (prg : Ram) (hc : WC prg) (a X Y s p n : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hst : R ((256 ||| (s.toUInt16 + 1) % 256) &&& 2047) = n) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 9 ⟨0x8F37, a, X, Y, s, p⟩ R =
        some (⟨0x8F47, prg (0x8F00 + n.toUInt16 &&& 32767) - prg (0x8EF5 + Y.toUInt16 &&& 32767), X,
          prg (0x8F00 + n.toUInt16 &&& 32767) - prg (0x8EF5 + Y.toUInt16 &&& 32767), s + 1, p'⟩,
          upd (upd R 3 a) 2 X) := by
  have k2 := stk1_ne 2 s (by decide)
  have k3 := stk1_ne 3 s (by decide)
  have kl := stk1_lt s
  have t0 := rom_ix 0x8F00 n (by decide)
  have t2 := rom_ix 0x8EF5 Y (by decide)
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F37, w8F38]
    nx [w8F39, w8F3A]
    nx [w8F3B, k2, k3, kl, hst]
    nx [w8F3C]
    nx [w8F3D, w8F3E, w8F3F, t0]
    nx [w8F40]
    nx [w8F41, w8F42, w8F43, t2, sbc_fst, c_or1]
    nx [w8F44]
    nx [w8F45, w8F46]
    rfl
  case f => simp [nz_4, hi, alu_4, or1_4]

set_option maxHeartbeats 4000000 in
/-- The terminator and the offset: `lda #0`, `sta $0304,x`, `inx` ×3, `stx $0300`. -/
theorem bT (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inW6 6 ⟨0x8F53, a, X, Y, s, p⟩ R =
        some (⟨0x8F5E, 0, X + 3, Y, s, p'⟩, upd (upd R (772 + X.toUInt16) 0) 768 (X + 3)) := by
  have x1 := ix_lt 772 X (by decide)
  have x2 := ix_m 772 X (by decide)
  have x3 := ix_nge 772 X (by decide)
  wc
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [w8F53, w8F54]
    nx [w8F55, w8F56, w8F57, x1, x2, x3]
    nx [w8F58]
    nx [w8F59]
    nx [w8F5A]
    nx [w8F5B, w8F5C, w8F5D]
    rfl
  case f => simp [nz_4, hi]

set_option maxHeartbeats 4000000 in
/-- `sta $00`, `jsr $8F11`: the return address `$8F0A` is pushed at `S` and `S - 1`. -/
theorem bP06 (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inW6 2 ⟨0x8F06, a, X, Y, s, p⟩ R = some (⟨0x8F11, a, X, Y, s + -2, p⟩,
      upd (upd (upd R 0 a) (stack s &&& 2047) 0x8F) (stack (s + -1) &&& 2047) 0x0A) := by
  wc
  nx [w8F06, w8F07]
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, Mode.size, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, w8F08, w8F09, w8F0A]
    exact ⟨by decide, rfl, rfl⟩
  rfl

set_option maxHeartbeats 4000000 in
/-- The `rts` at `$8F5E`, to `ret + 1` read from the stack. -/
theorem bRts (prg : Ram) (hc : WC prg) (a X Y s p lo hi8 : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h1 : R ((256 ||| (s.toUInt16 + 1) % 256) &&& 2047) = lo) (h2 : R ((256 ||| (s.toUInt16 + 2) % 256) &&& 2047) = hi8)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8) (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) :
    nrun prg inW6 1 ⟨0x8F5E, a, X, Y, s, p⟩ R =
      some (⟨(lo.toUInt16 ||| hi8.toUInt16 <<< 8) + 1, a, X, Y, s + 2, p⟩, R) := by
  have l1 := stk1_lt s
  have l2 := stk2_lt s
  wc
  nx [w8F5E, l1, l2, h1, h2, hr1, hr2]
  rfl

end Smb.Sim.Reader
