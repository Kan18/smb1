import Smb.Sim.Writer.StatusCode

/-!
# W4 (`ColorRotation`, `$89E1`, called by the `jsr` at `$AF38`): code facts and instruction blocks

The table `$89C3`-`$89E0` and the code `$89E1`-`$8A38` (`CR`), and the `jsr` at `$AF38` (`CJ`).
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

/-- Code bytes `$89C3`-`$8A38` in a ROM image `prg` (indexed like `Plain.prg`). -/
def CR (prg : Ram) : Prop :=
  prg 0x09C3 = 0x27 ∧ prg 0x09C4 = 0x27 ∧ prg 0x09C5 = 0x27 ∧ prg 0x09C6 = 0x17 ∧ prg 0x09C7 = 0x07 ∧ prg 0x09C8 = 0x17 ∧ prg 0x09C9 = 0x3F ∧ prg 0x09CA = 0x0C ∧ prg 0x09CB = 0x04 ∧ prg 0x09CC = 0xFF ∧ prg 0x09CD = 0xFF ∧ prg 0x09CE = 0xFF ∧ prg 0x09CF = 0xFF ∧ prg 0x09D0 = 0x00 ∧ prg 0x09D1 = 0x0F ∧ prg 0x09D2 = 0x07 ∧ prg 0x09D3 = 0x12 ∧ prg 0x09D4 = 0x0F ∧ prg 0x09D5 = 0x0F ∧ prg 0x09D6 = 0x07 ∧ prg 0x09D7 = 0x17 ∧ prg 0x09D8 = 0x0F ∧ prg 0x09D9 = 0x0F ∧ prg 0x09DA = 0x07 ∧ prg 0x09DB = 0x17 ∧ prg 0x09DC = 0x1C ∧ prg 0x09DD = 0x0F ∧ prg 0x09DE = 0x07 ∧ prg 0x09DF = 0x17 ∧ prg 0x09E0 = 0x00 ∧ prg 0x09E1 = 0xA5 ∧ prg 0x09E2 = 0x09 ∧ prg 0x09E3 = 0x29 ∧ prg 0x09E4 = 0x07 ∧ prg 0x09E5 = 0xD0 ∧ prg 0x09E6 = 0x51 ∧ prg 0x09E7 = 0xAE ∧ prg 0x09E8 = 0x00 ∧ prg 0x09E9 = 0x03 ∧ prg 0x09EA = 0xE0 ∧ prg 0x09EB = 0x31 ∧ prg 0x09EC = 0xB0 ∧ prg 0x09ED = 0x4A ∧ prg 0x09EE = 0xA8 ∧ prg 0x09EF = 0xB9 ∧ prg 0x09F0 = 0xC9 ∧ prg 0x09F1 = 0x89 ∧ prg 0x09F2 = 0x9D ∧ prg 0x09F3 = 0x01 ∧ prg 0x09F4 = 0x03 ∧ prg 0x09F5 = 0xE8 ∧ prg 0x09F6 = 0xC8 ∧ prg 0x09F7 = 0xC0 ∧ prg 0x09F8 = 0x08 ∧ prg 0x09F9 = 0x90 ∧ prg 0x09FA = 0xF4 ∧ prg 0x09FB = 0xAE ∧ prg 0x09FC = 0x00 ∧ prg 0x09FD = 0x03 ∧ prg 0x09FE = 0xA9 ∧ prg 0x09FF = 0x03 ∧ prg 0x0A00 = 0x85 ∧ prg 0x0A01 = 0x00 ∧ prg 0x0A02 = 0xAD ∧ prg 0x0A03 = 0x4E ∧ prg 0x0A04 = 0x07 ∧ prg 0x0A05 = 0x0A ∧ prg 0x0A06 = 0x0A ∧ prg 0x0A07 = 0xA8 ∧ prg 0x0A08 = 0xB9 ∧ prg 0x0A09 = 0xD1 ∧ prg 0x0A0A = 0x89 ∧ prg 0x0A0B = 0x9D ∧ prg 0x0A0C = 0x04 ∧ prg 0x0A0D = 0x03 ∧ prg 0x0A0E = 0xC8 ∧ prg 0x0A0F = 0xE8 ∧ prg 0x0A10 = 0xC6 ∧ prg 0x0A11 = 0x00 ∧ prg 0x0A12 = 0x10 ∧ prg 0x0A13 = 0xF4 ∧ prg 0x0A14 = 0xAE ∧ prg 0x0A15 = 0x00 ∧ prg 0x0A16 = 0x03 ∧ prg 0x0A17 = 0xAC ∧ prg 0x0A18 = 0xD4 ∧ prg 0x0A19 = 0x06 ∧ prg 0x0A1A = 0xB9 ∧ prg 0x0A1B = 0xC3 ∧ prg 0x0A1C = 0x89 ∧ prg 0x0A1D = 0x9D ∧ prg 0x0A1E = 0x05 ∧ prg 0x0A1F = 0x03 ∧ prg 0x0A20 = 0xAD ∧ prg 0x0A21 = 0x00 ∧ prg 0x0A22 = 0x03 ∧ prg 0x0A23 = 0x18 ∧ prg 0x0A24 = 0x69 ∧ prg 0x0A25 = 0x07 ∧ prg 0x0A26 = 0x8D ∧ prg 0x0A27 = 0x00 ∧ prg 0x0A28 = 0x03 ∧ prg 0x0A29 = 0xEE ∧ prg 0x0A2A = 0xD4 ∧ prg 0x0A2B = 0x06 ∧ prg 0x0A2C = 0xAD ∧ prg 0x0A2D = 0xD4 ∧ prg 0x0A2E = 0x06 ∧ prg 0x0A2F = 0xC9 ∧ prg 0x0A30 = 0x06 ∧ prg 0x0A31 = 0x90 ∧ prg 0x0A32 = 0x05 ∧ prg 0x0A33 = 0xA9 ∧ prg 0x0A34 = 0x00 ∧ prg 0x0A35 = 0x8D ∧ prg 0x0A36 = 0xD4 ∧ prg 0x0A37 = 0x06 ∧ prg 0x0A38 = 0x60

def CRBytes : List (UInt16 × UInt8) := [(0x89C3, 0x27), (0x89C4, 0x27), (0x89C5, 0x27), (0x89C6, 0x17), (0x89C7, 0x07), (0x89C8, 0x17), (0x89C9, 0x3F), (0x89CA, 0x0C), (0x89CB, 0x04), (0x89CC, 0xFF), (0x89CD, 0xFF), (0x89CE, 0xFF), (0x89CF, 0xFF), (0x89D0, 0x00), (0x89D1, 0x0F), (0x89D2, 0x07), (0x89D3, 0x12), (0x89D4, 0x0F), (0x89D5, 0x0F), (0x89D6, 0x07), (0x89D7, 0x17), (0x89D8, 0x0F), (0x89D9, 0x0F), (0x89DA, 0x07), (0x89DB, 0x17), (0x89DC, 0x1C), (0x89DD, 0x0F), (0x89DE, 0x07), (0x89DF, 0x17), (0x89E0, 0x00), (0x89E1, 0xA5), (0x89E2, 0x09), (0x89E3, 0x29), (0x89E4, 0x07), (0x89E5, 0xD0), (0x89E6, 0x51), (0x89E7, 0xAE), (0x89E8, 0x00), (0x89E9, 0x03), (0x89EA, 0xE0), (0x89EB, 0x31), (0x89EC, 0xB0), (0x89ED, 0x4A), (0x89EE, 0xA8), (0x89EF, 0xB9), (0x89F0, 0xC9), (0x89F1, 0x89), (0x89F2, 0x9D), (0x89F3, 0x01), (0x89F4, 0x03), (0x89F5, 0xE8), (0x89F6, 0xC8), (0x89F7, 0xC0), (0x89F8, 0x08), (0x89F9, 0x90), (0x89FA, 0xF4), (0x89FB, 0xAE), (0x89FC, 0x00), (0x89FD, 0x03), (0x89FE, 0xA9), (0x89FF, 0x03), (0x8A00, 0x85), (0x8A01, 0x00), (0x8A02, 0xAD), (0x8A03, 0x4E), (0x8A04, 0x07), (0x8A05, 0x0A), (0x8A06, 0x0A), (0x8A07, 0xA8), (0x8A08, 0xB9), (0x8A09, 0xD1), (0x8A0A, 0x89), (0x8A0B, 0x9D), (0x8A0C, 0x04), (0x8A0D, 0x03), (0x8A0E, 0xC8), (0x8A0F, 0xE8), (0x8A10, 0xC6), (0x8A11, 0x00), (0x8A12, 0x10), (0x8A13, 0xF4), (0x8A14, 0xAE), (0x8A15, 0x00), (0x8A16, 0x03), (0x8A17, 0xAC), (0x8A18, 0xD4), (0x8A19, 0x06), (0x8A1A, 0xB9), (0x8A1B, 0xC3), (0x8A1C, 0x89), (0x8A1D, 0x9D), (0x8A1E, 0x05), (0x8A1F, 0x03), (0x8A20, 0xAD), (0x8A21, 0x00), (0x8A22, 0x03), (0x8A23, 0x18), (0x8A24, 0x69), (0x8A25, 0x07), (0x8A26, 0x8D), (0x8A27, 0x00), (0x8A28, 0x03), (0x8A29, 0xEE), (0x8A2A, 0xD4), (0x8A2B, 0x06), (0x8A2C, 0xAD), (0x8A2D, 0xD4), (0x8A2E, 0x06), (0x8A2F, 0xC9), (0x8A30, 0x06), (0x8A31, 0x90), (0x8A32, 0x05), (0x8A33, 0xA9), (0x8A34, 0x00), (0x8A35, 0x8D), (0x8A36, 0xD4), (0x8A37, 0x06), (0x8A38, 0x60)]

theorem romB_CR : CRBytes.all (fun q => romB q.1 == q.2) = true := by native_decide

theorem CR_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : CR prg := by
  have hb := romB_CR
  simp only [CRBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97, r98, r99, r100, r101, r102, r103, r104, r105, r106, r107, r108, r109, r110, r111, r112, r113, r114, r115, r116, r117⟩ := hb
  exact ⟨(h 0x89C3 (by decide)).trans r0,
    (h 0x89C4 (by decide)).trans r1,
    (h 0x89C5 (by decide)).trans r2,
    (h 0x89C6 (by decide)).trans r3,
    (h 0x89C7 (by decide)).trans r4,
    (h 0x89C8 (by decide)).trans r5,
    (h 0x89C9 (by decide)).trans r6,
    (h 0x89CA (by decide)).trans r7,
    (h 0x89CB (by decide)).trans r8,
    (h 0x89CC (by decide)).trans r9,
    (h 0x89CD (by decide)).trans r10,
    (h 0x89CE (by decide)).trans r11,
    (h 0x89CF (by decide)).trans r12,
    (h 0x89D0 (by decide)).trans r13,
    (h 0x89D1 (by decide)).trans r14,
    (h 0x89D2 (by decide)).trans r15,
    (h 0x89D3 (by decide)).trans r16,
    (h 0x89D4 (by decide)).trans r17,
    (h 0x89D5 (by decide)).trans r18,
    (h 0x89D6 (by decide)).trans r19,
    (h 0x89D7 (by decide)).trans r20,
    (h 0x89D8 (by decide)).trans r21,
    (h 0x89D9 (by decide)).trans r22,
    (h 0x89DA (by decide)).trans r23,
    (h 0x89DB (by decide)).trans r24,
    (h 0x89DC (by decide)).trans r25,
    (h 0x89DD (by decide)).trans r26,
    (h 0x89DE (by decide)).trans r27,
    (h 0x89DF (by decide)).trans r28,
    (h 0x89E0 (by decide)).trans r29,
    (h 0x89E1 (by decide)).trans r30,
    (h 0x89E2 (by decide)).trans r31,
    (h 0x89E3 (by decide)).trans r32,
    (h 0x89E4 (by decide)).trans r33,
    (h 0x89E5 (by decide)).trans r34,
    (h 0x89E6 (by decide)).trans r35,
    (h 0x89E7 (by decide)).trans r36,
    (h 0x89E8 (by decide)).trans r37,
    (h 0x89E9 (by decide)).trans r38,
    (h 0x89EA (by decide)).trans r39,
    (h 0x89EB (by decide)).trans r40,
    (h 0x89EC (by decide)).trans r41,
    (h 0x89ED (by decide)).trans r42,
    (h 0x89EE (by decide)).trans r43,
    (h 0x89EF (by decide)).trans r44,
    (h 0x89F0 (by decide)).trans r45,
    (h 0x89F1 (by decide)).trans r46,
    (h 0x89F2 (by decide)).trans r47,
    (h 0x89F3 (by decide)).trans r48,
    (h 0x89F4 (by decide)).trans r49,
    (h 0x89F5 (by decide)).trans r50,
    (h 0x89F6 (by decide)).trans r51,
    (h 0x89F7 (by decide)).trans r52,
    (h 0x89F8 (by decide)).trans r53,
    (h 0x89F9 (by decide)).trans r54,
    (h 0x89FA (by decide)).trans r55,
    (h 0x89FB (by decide)).trans r56,
    (h 0x89FC (by decide)).trans r57,
    (h 0x89FD (by decide)).trans r58,
    (h 0x89FE (by decide)).trans r59,
    (h 0x89FF (by decide)).trans r60,
    (h 0x8A00 (by decide)).trans r61,
    (h 0x8A01 (by decide)).trans r62,
    (h 0x8A02 (by decide)).trans r63,
    (h 0x8A03 (by decide)).trans r64,
    (h 0x8A04 (by decide)).trans r65,
    (h 0x8A05 (by decide)).trans r66,
    (h 0x8A06 (by decide)).trans r67,
    (h 0x8A07 (by decide)).trans r68,
    (h 0x8A08 (by decide)).trans r69,
    (h 0x8A09 (by decide)).trans r70,
    (h 0x8A0A (by decide)).trans r71,
    (h 0x8A0B (by decide)).trans r72,
    (h 0x8A0C (by decide)).trans r73,
    (h 0x8A0D (by decide)).trans r74,
    (h 0x8A0E (by decide)).trans r75,
    (h 0x8A0F (by decide)).trans r76,
    (h 0x8A10 (by decide)).trans r77,
    (h 0x8A11 (by decide)).trans r78,
    (h 0x8A12 (by decide)).trans r79,
    (h 0x8A13 (by decide)).trans r80,
    (h 0x8A14 (by decide)).trans r81,
    (h 0x8A15 (by decide)).trans r82,
    (h 0x8A16 (by decide)).trans r83,
    (h 0x8A17 (by decide)).trans r84,
    (h 0x8A18 (by decide)).trans r85,
    (h 0x8A19 (by decide)).trans r86,
    (h 0x8A1A (by decide)).trans r87,
    (h 0x8A1B (by decide)).trans r88,
    (h 0x8A1C (by decide)).trans r89,
    (h 0x8A1D (by decide)).trans r90,
    (h 0x8A1E (by decide)).trans r91,
    (h 0x8A1F (by decide)).trans r92,
    (h 0x8A20 (by decide)).trans r93,
    (h 0x8A21 (by decide)).trans r94,
    (h 0x8A22 (by decide)).trans r95,
    (h 0x8A23 (by decide)).trans r96,
    (h 0x8A24 (by decide)).trans r97,
    (h 0x8A25 (by decide)).trans r98,
    (h 0x8A26 (by decide)).trans r99,
    (h 0x8A27 (by decide)).trans r100,
    (h 0x8A28 (by decide)).trans r101,
    (h 0x8A29 (by decide)).trans r102,
    (h 0x8A2A (by decide)).trans r103,
    (h 0x8A2B (by decide)).trans r104,
    (h 0x8A2C (by decide)).trans r105,
    (h 0x8A2D (by decide)).trans r106,
    (h 0x8A2E (by decide)).trans r107,
    (h 0x8A2F (by decide)).trans r108,
    (h 0x8A30 (by decide)).trans r109,
    (h 0x8A31 (by decide)).trans r110,
    (h 0x8A32 (by decide)).trans r111,
    (h 0x8A33 (by decide)).trans r112,
    (h 0x8A34 (by decide)).trans r113,
    (h 0x8A35 (by decide)).trans r114,
    (h 0x8A36 (by decide)).trans r115,
    (h 0x8A37 (by decide)).trans r116,
    (h 0x8A38 (by decide)).trans r117⟩

set_option hygiene false in
macro "cr" : tactic => `(tactic| (simp only [CR] at hc; obtain ⟨c89C3, c89C4, c89C5, c89C6, c89C7, c89C8, c89C9, c89CA, c89CB, c89CC, c89CD, c89CE, c89CF, c89D0, c89D1, c89D2, c89D3, c89D4, c89D5, c89D6, c89D7, c89D8, c89D9, c89DA, c89DB, c89DC, c89DD, c89DE, c89DF, c89E0, c89E1, c89E2, c89E3, c89E4, c89E5, c89E6, c89E7, c89E8, c89E9, c89EA, c89EB, c89EC, c89ED, c89EE, c89EF, c89F0, c89F1, c89F2, c89F3, c89F4, c89F5, c89F6, c89F7, c89F8, c89F9, c89FA, c89FB, c89FC, c89FD, c89FE, c89FF, c8A00, c8A01, c8A02, c8A03, c8A04, c8A05, c8A06, c8A07, c8A08, c8A09, c8A0A, c8A0B, c8A0C, c8A0D, c8A0E, c8A0F, c8A10, c8A11, c8A12, c8A13, c8A14, c8A15, c8A16, c8A17, c8A18, c8A19, c8A1A, c8A1B, c8A1C, c8A1D, c8A1E, c8A1F, c8A20, c8A21, c8A22, c8A23, c8A24, c8A25, c8A26, c8A27, c8A28, c8A29, c8A2A, c8A2B, c8A2C, c8A2D, c8A2E, c8A2F, c8A30, c8A31, c8A32, c8A33, c8A34, c8A35, c8A36, c8A37, c8A38⟩ := hc))

/-- Code bytes `$AF38`-`$AF3A` in a ROM image `prg` (indexed like `Plain.prg`). -/
def CJ (prg : Ram) : Prop :=
  prg 0x2F38 = 0x20 ∧ prg 0x2F39 = 0xE1 ∧ prg 0x2F3A = 0x89

def CJBytes : List (UInt16 × UInt8) := [(0xAF38, 0x20), (0xAF39, 0xE1), (0xAF3A, 0x89)]

theorem romB_CJ : CJBytes.all (fun q => romB q.1 == q.2) = true := by native_decide

theorem CJ_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : CJ prg := by
  have hb := romB_CJ
  simp only [CJBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨r0, r1, r2⟩ := hb
  exact ⟨(h 0xAF38 (by decide)).trans r0,
    (h 0xAF39 (by decide)).trans r1,
    (h 0xAF3A (by decide)).trans r2⟩

set_option hygiene false in
macro "cj" : tactic => `(tactic| (simp only [CJ] at hc; obtain ⟨jAF38, jAF39, jAF3A⟩ := hc))

/-- The PCs of the colour rotation call: the `jsr` and the routine. -/
def inCR (a : UInt16) : Bool := a == 0xAF38 || (0x89E1 ≤ a && a ≤ 0x8A38)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem cJsrS (prg : Ram) (hc : CJ prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inCR 1 ⟨0xAF38, a, X, Y, s, p⟩ R = some (⟨base 0xE1 0x89, a, X, Y, s + -2, p⟩,
      upd (upd R (stack s &&& 2047) 0xAF) (stack (s + -1) &&& 2047) 0x3A) := by
  cj
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
        accessOk, eval, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
        relTarget, regOf, Mach.storeOk, applyW_cons, jAF38, jAF39, jAF3A]
    exact ⟨hi, ⟨by simp only [base]; decide, hi⟩, rfl, rfl⟩
  rfl

theorem stF9 : (stack 0xF9 &&& 2047) = 0x1F9 ∧ (stack ((0xF9 : UInt8) + -1) &&& 2047) = 0x1F8 ∧
    base 0xE1 0x89 = 0x89E1 ∧ (0xF9 : UInt8) + -2 = 0xF7 := by simp only [base, stack]; decide

/-- `jsr $89E1` at `$AF38`, S = `$F9`: `$AF3A` pushed at `$1F9`/`$1F8`. -/
theorem cJsr (prg : Ram) (hc : CJ prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    nrun prg inCR 1 ⟨0xAF38, a, X, Y, 0xF9, p⟩ R = some (⟨0x89E1, a, X, Y, 0xF7, p⟩, upd (upd R 0x1F9 0xAF) 0x1F8 0x3A) := by
  have h := cJsrS prg hc a X Y 0xF9 p R hi
  obtain ⟨e1, e2, e3, e4⟩ := stF9
  rw [e1, e2, e3, e4] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- The `rts` at `$8A38`, S = `$F7`, back to `$AF3B`. -/
theorem cRts (prg : Ram) (hc : CR prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h1 : R 0x1F8 = 0x3A) (h2 : R 0x1F9 = 0xAF) :
    nrun prg inCR 1 ⟨0x8A38, a, X, Y, 0xF7, p⟩ R = some (⟨0xAF3B, a, X, Y, 0xF9, p⟩, R) := by
  cr
  nx [c8A38, h1, h2]
  rfl

theorem alu1_z (a m p : UInt8) : ((aluFn 1 a m p).snd &&& 2 = 0) ↔ a &&& m ≠ 0 := by
  simp only [aluFn]; exact nz_z _ _

set_option maxHeartbeats 4000000 in
/-- `lda $09`, `and #7`, `bne`: not this frame. -/
theorem cB0nz (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h9 : R 9 &&& 7 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 3 ⟨0x89E1, a, X, Y, s, p⟩ R = some (⟨0x8A38, R 9 &&& 7, X, Y, s, p'⟩, R) := by
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89E1, c89E2]
    nx [c89E3, c89E4]
    nx [c89E5, c89E6, alu1_z, h9]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option maxHeartbeats 4000000 in
/-- `lda $09`, `and #7`, `bne`: this frame. -/
theorem cB0z (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h9 : R 9 &&& 7 = 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 3 ⟨0x89E1, a, X, Y, s, p⟩ R = some (⟨0x89E7, 0, X, Y, s, p'⟩, R) := by
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89E1, c89E2]
    nx [c89E3, c89E4]
    nx [c89E5, c89E6, alu1_z, h9]
    rfl
  case f => simp [nz_4, hi, alu_4]

set_option hygiene false in
/-- `nx`, closing a leftover I-flag conjunct after a compare. -/
macro "nxc" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, relTarget, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, upd_same, shift_4, alu_4, shift0_fst,
      shift1_fst, shift0_c, shift1_c, alu0_fst, alu1_fst, alu0_c, alu1_c, nz_c, nz_z, nz_4, or1_4, stack, upd_other, $ls,*]
    try exact ⟨by simp only [or_fc_4, clr_fc_4, nz_4]; exact hi, rfl, rfl⟩))

set_option hygiene false in
/-- `nx` with `base` simplified, closing a leftover I-flag conjunct from a hypothesis. -/
macro "nxk" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, relTarget, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, upd_same, shift_4, alu_4, shift0_fst,
      shift1_fst, shift0_c, shift1_c, alu0_fst, alu1_fst, alu0_c, alu1_c, nz_c, nz_z, nz_4, or1_4, stack, upd_other, $ls,*]
    try simp [base, Mach.storeOk, Plain.memRead, Plain.inRam, applyW_nil, applyW_cons, upd_same, nz_i, shift_4, alu_4, nz_4, stack, upd_other, $ls,*]
    try exact ⟨by assumption, rfl, rfl⟩))

theorem clr_fc_4 (v : UInt8) : (v &&& ~~~CPU.FC) &&& 4 = v &&& 4 := by simp only [CPU.FC]; bv_decide
theorem fc_or1 (v : UInt8) : (v ||| CPU.FC) &&& 1 = 1 := by simp only [CPU.FC]; bv_decide
theorem fc_clr1 (v : UInt8) : (v &&& ~~~CPU.FC) &&& 1 = 0 := by simp only [CPU.FC]; bv_decide

set_option maxHeartbeats 4000000 in
/-- `ldx $0300`, `cpx #$31`, `bcs`: no room. -/
theorem cB1hi (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (ho : 0x31 ≤ R 0x300) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 3 ⟨0x89E7, a, X, Y, s, p⟩ R = some (⟨0x8A38, a, R 0x300, Y, s, p'⟩, R) := by
  have hfc : ¬ (nz p (R 0x300) ||| CPU.FC) &&& 4 = 0 := by rw [or_fc_4, nz_4]; exact hi
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89E7, c89E8, c89E9]
    nxh [c89EA, c89EB, ho]
    nxh [c89EC, c89ED, ho, nz_c, fc_or1]
    rfl
  case f => simp [nz_4, hfc]

set_option maxHeartbeats 4000000 in
/-- `ldx $0300`, `cpx #$31`, `bcs`, `tay`: room. -/
theorem cB1lo (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (ho : ¬ 0x31 ≤ R 0x300) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 4 ⟨0x89E7, a, X, Y, s, p⟩ R = some (⟨0x89EF, a, R 0x300, a, s, p'⟩, R) := by
  have hfc : ¬ (nz p (R 0x300) &&& ~~~CPU.FC) &&& 4 = 0 := by rw [clr_fc_4, nz_4]; exact hi
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89E7, c89E8, c89E9]
    nxh [c89EA, c89EB, ho]
    nxh [c89EC, c89ED, ho, nz_c, fc_clr1]
    nxh [c89EE]
    rfl
  case f => simp [nz_4, hfc]

theorem cpy_b (y m p : UInt8) : ((if y ≥ m then p ||| CPU.FC else p &&& ~~~CPU.FC) &&& 1 = 0) ↔ ¬ y ≥ m := by
  by_cases h : y ≥ m <;> simp only [h, if_true, if_false, fc_or1, fc_clr1] <;> decide

set_option maxHeartbeats 4000000 in
/-- One pass of the header copy `$89EF`-`$89F9`, going round again. -/
theorem iterC (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hy : ¬ 8 ≤ Y + 1) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x89EF, a, X, Y, s, p⟩ R =
        some (⟨0x89EF, prg (0x89C9 + Y.toUInt16 &&& 32767), X + 1, Y + 1, s, p'⟩,
          upd R (769 + X.toUInt16) (prg (0x89C9 + Y.toUInt16 &&& 32767))) := by
  have x1 := ix_lt 769 X (by decide)
  have x2 := ix_m 769 X (by decide)
  have x3 := ix_nge 769 X (by decide)
  have t1 := rom_ix 0x89C9 Y (by decide)
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89EF, c89F0, c89F1, t1]
    nx [c89F2, c89F3, c89F4, x1, x2, x3]
    nx [c89F5]
    nx [c89F6]
    nxc [c89F7, c89F8, hy]
    nxc [c89F9, c89FA, nz_c, fc_clr1, hy]
    rfl
  case f => simp only [nz_4, clr_fc_4]; exact hi

set_option maxHeartbeats 4000000 in
/-- The last pass of the header copy, on to `$89FB`. -/
theorem iterC7 (prg : Ram) (hc : CR prg) (a X s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x89EF, a, X, 7, s, p⟩ R =
        some (⟨0x89FB, 0, X + 1, 8, s, p'⟩, upd R (769 + X.toUInt16) 0) := by
  have x1 := ix_lt 769 X (by decide)
  have x2 := ix_m 769 X (by decide)
  have x3 := ix_nge 769 X (by decide)
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89EF, c89F0, c89F1, c89D0]
    nx [c89F2, c89F3, c89F4, x1, x2, x3]
    nx [c89F5]
    nx [c89F6]
    nxc [c89F7, c89F8]
    nxc [c89F9, c89FA, nz_c, fc_or1]
    rfl
  case f => simp only [nz_4, or_fc_4]; exact hi

set_option maxHeartbeats 4000000 in
/-- `ldx $0300`, `lda #3`, `sta $00`, `lda $074E`, `asl` ×2, `tay`. -/
theorem cB3 (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 7 ⟨0x89FB, a, X, Y, s, p⟩ R =
        some (⟨0x8A08, R 0x74E <<< 1 <<< 1, R 0x300, R 0x74E <<< 1 <<< 1, s, p'⟩, upd R 0 3) := by
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c89FB, c89FC, c89FD]
    nx [c89FE, c89FF]
    nx [c8A00, c8A01]
    nx [c8A02, c8A03, c8A04]
    nx [c8A05]
    nx [c8A06]
    nx [c8A07]
    rfl
  case f => simp [nz_4, hi, shift_4]

theorem nz_n (p v : UInt8) : (nz p v &&& (128 : UInt8) = 0) ↔ v &&& 128 = 0 := by
  simp only [nz, CPU.FN, CPU.FZ]; cases h : (v == 0) <;> simp <;> bv_decide

set_option maxHeartbeats 4000000 in
/-- One pass of the payload copy `$8A08`-`$8A12`, going round again. -/
theorem iterP (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hn : (R 0 - 1) &&& 128 = 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x8A08, a, X, Y, s, p⟩ R =
        some (⟨0x8A08, prg (0x89D1 + Y.toUInt16 &&& 32767), X + 1, Y + 1, s, p'⟩,
          upd (upd R (772 + X.toUInt16) (prg (0x89D1 + Y.toUInt16 &&& 32767))) 0 (R 0 - 1)) := by
  have x1 := ix_lt 772 X (by decide)
  have x2 := ix_m 772 X (by decide)
  have x3 := ix_nge 772 X (by decide)
  have t1 := rom_ix 0x89D1 Y (by decide)
  have n0 : (0 : UInt16) ≠ 772 + X.toUInt16 := by bv_decide
  have hn' : (R 0 + -1) &&& 128 = 0 := by rw [neg1]; exact hn
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c8A08, c8A09, c8A0A, t1]
    nx [c8A0B, c8A0C, c8A0D, x1, x2, x3]
    nx [c8A0E]
    nx [c8A0F]
    nx [c8A10, c8A11, shift5, n0]
    nx [c8A12, c8A13, nz_n, hn']
    simp only [neg1, hn, if_true]
    rfl
  case f => simp [nz_4, hi]

set_option maxHeartbeats 4000000 in
/-- The last pass of the payload copy, on to `$8A14`. -/
theorem iterP0 (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hn : ¬ (R 0 - 1) &&& 128 = 0) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x8A08, a, X, Y, s, p⟩ R =
        some (⟨0x8A14, prg (0x89D1 + Y.toUInt16 &&& 32767), X + 1, Y + 1, s, p'⟩,
          upd (upd R (772 + X.toUInt16) (prg (0x89D1 + Y.toUInt16 &&& 32767))) 0 (R 0 - 1)) := by
  have x1 := ix_lt 772 X (by decide)
  have x2 := ix_m 772 X (by decide)
  have x3 := ix_nge 772 X (by decide)
  have t1 := rom_ix 0x89D1 Y (by decide)
  have n0 : (0 : UInt16) ≠ 772 + X.toUInt16 := by bv_decide
  have hn' : ¬ (R 0 + -1) &&& 128 = 0 := by rw [neg1]; exact hn
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c8A08, c8A09, c8A0A, t1]
    nx [c8A0B, c8A0C, c8A0D, x1, x2, x3]
    nx [c8A0E]
    nx [c8A0F]
    nx [c8A10, c8A11, shift5, n0]
    nx [c8A12, c8A13, nz_n, hn']
    simp only [neg1]
    rfl
  case f => simp [nz_4, hi]

theorem a254_4 (v : UInt8) : (v &&& 254) &&& 4 = v &&& 4 := by bv_decide
theorem a254_1 (v : UInt8) : (v &&& 254) &&& 1 = 0 := by bv_decide

set_option maxHeartbeats 4000000 in
/-- `ldx $0300`, `ldy $06D4`, `lda $89C3,y`, `sta $0305,x`, `lda $0300`, `clc`, `adc #7`, `sta $0300`. -/
theorem cB4 (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 8 ⟨0x8A14, a, X, Y, s, p⟩ R =
        some (⟨0x8A29, a', R 0x300, R 0x6D4, s, p'⟩,
          upd (upd R (773 + (R 0x300).toUInt16) (prg (0x89C3 + (R 0x6D4).toUInt16 &&& 32767))) 768 (R 0x300 + 7)) := by
  have x1 := ix_lt 773 (R 0x300) (by decide)
  have x2 := ix_m 773 (R 0x300) (by decide)
  have x3 := ix_nge 773 (R 0x300) (by decide)
  have t1 := rom_ix 0x89C3 (R 0x6D4) (by decide)
  have n0 : (768 : UInt16) ≠ 773 + (R 0x300).toUInt16 := by bv_decide
  have hfc : ¬ (nz p (R 0x300) &&& 254) &&& 4 = 0 := by rw [a254_4, nz_4]; exact hi
  cr
  refine ⟨?a1, ?p1, ?f, ?r⟩
  case r =>
    nx [c8A14, c8A15, c8A16]
    nx [c8A17, c8A18, c8A19]
    nx [c8A1A, c8A1B, c8A1C, t1]
    nx [c8A1D, c8A1E, c8A1F, x1, x2, x3]
    nx [c8A20, c8A21, c8A22, n0]
    nxh [c8A23]
    nxh [c8A24, c8A25, adc_c0, a254_1]
    nxk [c8A26, c8A27, c8A28]
    rfl
  case f => simp [nz_4, hi, alu_4, a254_4]

theorem shift4 (v p : UInt8) : shiftFn 4 v p = (v + 1, nz p (v + 1)) := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `inc $06D4`, `lda $06D4`, `cmp #6`, `bcc`: the counter goes on. -/
theorem cB5lo (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h6 : ¬ R 0x6D4 + 1 ≥ 6) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 4 ⟨0x8A29, a, X, Y, s, p⟩ R =
        some (⟨0x8A38, R 0x6D4 + 1, X, Y, s, p'⟩, upd R 0x6D4 (R 0x6D4 + 1)) := by
  have hfc : ¬ (nz p (R 0x6D4 + 1) &&& 254) &&& 4 = 0 := by rw [a254_4, nz_4]; exact hi
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c8A29, c8A2A, c8A2B, rmwBase, Plan.Mach.isCtrl, shift4]
    nx [c8A2C, c8A2D, c8A2E]
    nxh [c8A2F, c8A30, cmp_eq, h6]
    nxh [c8A31, c8A32, nz_c, a254_1]
    rfl
  case f => simp [nz_4, hfc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `inc $06D4`, `lda $06D4`, `cmp #6`, `bcc`, `lda #0`, `sta $06D4`: the counter wraps. -/
theorem cB5hi (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (h6 : R 0x6D4 + 1 ≥ 6) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x8A29, a, X, Y, s, p⟩ R =
        some (⟨0x8A38, 0, X, Y, s, p'⟩, upd (upd R 0x6D4 (R 0x6D4 + 1)) 0x6D4 0) := by
  have hfc : ¬ (nz p (R 0x6D4 + 1) ||| 1) &&& 4 = 0 := by rw [or1_4, nz_4]; exact hi
  cr
  refine ⟨?p1, ?f, ?r⟩
  case r =>
    nx [c8A29, c8A2A, c8A2B, rmwBase, Plan.Mach.isCtrl, shift4]
    nx [c8A2C, c8A2D, c8A2E]
    nx [c8A2F, c8A30, cmp_eq, h6]
    nx [c8A31, c8A32, nz_c, c_or1]
    nx [c8A33, c8A34]
    nx [c8A35, c8A36, c8A37]
    rfl
  case f => simp [nz_4, hfc]

end Smb.Sim.Reader
