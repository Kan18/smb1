import Smb.Sim.Reader.Step
import Smb.Sim.Committed

/-!
# R1: the VRAM reader consumes one record, on `Mach δ`, for every device

`record_step`: from UpdateScreen's record-loop head `$8EDD` with the pointer `$00/$01 = P` at a record (header
byte `≠ 0`, length `c &&& $3F ≠ 0`), the run returns to `$8EDD` with the pointer at `P + recSize c`. Every
instruction on the way is good and at a reader PC (`$8E92`-`$8EF3`), and none is `bad`. RAM changes only at
`$00`, `$01`, `$0778` (bit 2 from the control byte's bit 7) and the stack bytes `$01F8`-`$01FA` (S = `$FA` at the
head). `record_chain` states the same with the pointer at offset `i` of buffer `b ∈ {$301, $341}`, in
`Smb.Committed`'s terms.

Hypotheses: S = `$FA` at `$8EDD`, which is the value when UpdateScreen is called from `$80C3` with S = `$FC`
(the segment `At 0x80C3 0xFC`). The I flag is set, NMIs are off, and `$0778 < $80`, so the `sta $2000` at
`$8EED` keeps NMIs off. `P ≤ $7FD`. No bound on the payload's end is needed: `lda ($00),Y` with a pointer at or
below `$1F00` reads RAM or its mirror whatever Y is, and the payload bytes only go to `$2007`.

How: the generic `Smb.Sim.Reader.Step` (`nxt`/`nrun`, `ms_run`, `ms_load`) turns `Mach` runs into a pure step
function. Each block of the reader is computed in it by `simp` (`nx`), and the byte loop is done by induction
(`loopN`, `loopR`).

The file is split into the header with the control write, the byte loop and the pointer advance.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

/-- The reader's code bytes, `$8E92`-`$8EF3`, in a ROM image `prg` (indexed like `Plain.prg`). -/
def RC (prg : Ram) : Prop :=
    prg 0x0E92 = 0x8D ∧
    prg 0x0E93 = 0x06 ∧
    prg 0x0E94 = 0x20 ∧
    prg 0x0E95 = 0xC8 ∧
    prg 0x0E96 = 0xB1 ∧
    prg 0x0E97 = 0x00 ∧
    prg 0x0E98 = 0x8D ∧
    prg 0x0E99 = 0x06 ∧
    prg 0x0E9A = 0x20 ∧
    prg 0x0E9B = 0xC8 ∧
    prg 0x0E9C = 0xB1 ∧
    prg 0x0E9D = 0x00 ∧
    prg 0x0E9E = 0x0A ∧
    prg 0x0E9F = 0x48 ∧
    prg 0x0EA0 = 0xAD ∧
    prg 0x0EA1 = 0x78 ∧
    prg 0x0EA2 = 0x07 ∧
    prg 0x0EA3 = 0x09 ∧
    prg 0x0EA4 = 0x04 ∧
    prg 0x0EA5 = 0xB0 ∧
    prg 0x0EA6 = 0x02 ∧
    prg 0x0EA7 = 0x29 ∧
    prg 0x0EA8 = 0xFB ∧
    prg 0x0EA9 = 0x20 ∧
    prg 0x0EAA = 0xED ∧
    prg 0x0EAB = 0x8E ∧
    prg 0x0EAC = 0x68 ∧
    prg 0x0EAD = 0x0A ∧
    prg 0x0EAE = 0x90 ∧
    prg 0x0EAF = 0x03 ∧
    prg 0x0EB0 = 0x09 ∧
    prg 0x0EB1 = 0x02 ∧
    prg 0x0EB2 = 0xC8 ∧
    prg 0x0EB3 = 0x4A ∧
    prg 0x0EB4 = 0x4A ∧
    prg 0x0EB5 = 0xAA ∧
    prg 0x0EB6 = 0xB0 ∧
    prg 0x0EB7 = 0x01 ∧
    prg 0x0EB8 = 0xC8 ∧
    prg 0x0EB9 = 0xB1 ∧
    prg 0x0EBA = 0x00 ∧
    prg 0x0EBB = 0x8D ∧
    prg 0x0EBC = 0x07 ∧
    prg 0x0EBD = 0x20 ∧
    prg 0x0EBE = 0xCA ∧
    prg 0x0EBF = 0xD0 ∧
    prg 0x0EC0 = 0xF5 ∧
    prg 0x0EC1 = 0x38 ∧
    prg 0x0EC2 = 0x98 ∧
    prg 0x0EC3 = 0x65 ∧
    prg 0x0EC4 = 0x00 ∧
    prg 0x0EC5 = 0x85 ∧
    prg 0x0EC6 = 0x00 ∧
    prg 0x0EC7 = 0xA9 ∧
    prg 0x0EC8 = 0x00 ∧
    prg 0x0EC9 = 0x65 ∧
    prg 0x0ECA = 0x01 ∧
    prg 0x0ECB = 0x85 ∧
    prg 0x0ECC = 0x01 ∧
    prg 0x0ECD = 0xA9 ∧
    prg 0x0ECE = 0x3F ∧
    prg 0x0ECF = 0x8D ∧
    prg 0x0ED0 = 0x06 ∧
    prg 0x0ED1 = 0x20 ∧
    prg 0x0ED2 = 0xA9 ∧
    prg 0x0ED3 = 0x00 ∧
    prg 0x0ED4 = 0x8D ∧
    prg 0x0ED5 = 0x06 ∧
    prg 0x0ED6 = 0x20 ∧
    prg 0x0ED7 = 0x8D ∧
    prg 0x0ED8 = 0x06 ∧
    prg 0x0ED9 = 0x20 ∧
    prg 0x0EDA = 0x8D ∧
    prg 0x0EDB = 0x06 ∧
    prg 0x0EDC = 0x20 ∧
    prg 0x0EDD = 0xAE ∧
    prg 0x0EDE = 0x02 ∧
    prg 0x0EDF = 0x20 ∧
    prg 0x0EE0 = 0xA0 ∧
    prg 0x0EE1 = 0x00 ∧
    prg 0x0EE2 = 0xB1 ∧
    prg 0x0EE3 = 0x00 ∧
    prg 0x0EE4 = 0xD0 ∧
    prg 0x0EE5 = 0xAC ∧
    prg 0x0EE6 = 0x8D ∧
    prg 0x0EE7 = 0x05 ∧
    prg 0x0EE8 = 0x20 ∧
    prg 0x0EE9 = 0x8D ∧
    prg 0x0EEA = 0x05 ∧
    prg 0x0EEB = 0x20 ∧
    prg 0x0EEC = 0x60 ∧
    prg 0x0EED = 0x8D ∧
    prg 0x0EEE = 0x00 ∧
    prg 0x0EEF = 0x20 ∧
    prg 0x0EF0 = 0x8D ∧
    prg 0x0EF1 = 0x78 ∧
    prg 0x0EF2 = 0x07 ∧
    prg 0x0EF3 = 0x60

def readerBytes : List (UInt16 × UInt8) := [(0x8E92, 0x8D), (0x8E93, 0x06), (0x8E94, 0x20), (0x8E95, 0xC8), (0x8E96, 0xB1), (0x8E97, 0x00), (0x8E98, 0x8D), (0x8E99, 0x06), (0x8E9A, 0x20), (0x8E9B, 0xC8), (0x8E9C, 0xB1), (0x8E9D, 0x00), (0x8E9E, 0x0A), (0x8E9F, 0x48), (0x8EA0, 0xAD), (0x8EA1, 0x78), (0x8EA2, 0x07), (0x8EA3, 0x09), (0x8EA4, 0x04), (0x8EA5, 0xB0), (0x8EA6, 0x02), (0x8EA7, 0x29), (0x8EA8, 0xFB), (0x8EA9, 0x20), (0x8EAA, 0xED), (0x8EAB, 0x8E), (0x8EAC, 0x68), (0x8EAD, 0x0A), (0x8EAE, 0x90), (0x8EAF, 0x03), (0x8EB0, 0x09), (0x8EB1, 0x02), (0x8EB2, 0xC8), (0x8EB3, 0x4A), (0x8EB4, 0x4A), (0x8EB5, 0xAA), (0x8EB6, 0xB0), (0x8EB7, 0x01), (0x8EB8, 0xC8), (0x8EB9, 0xB1), (0x8EBA, 0x00), (0x8EBB, 0x8D), (0x8EBC, 0x07), (0x8EBD, 0x20), (0x8EBE, 0xCA), (0x8EBF, 0xD0), (0x8EC0, 0xF5), (0x8EC1, 0x38), (0x8EC2, 0x98), (0x8EC3, 0x65), (0x8EC4, 0x00), (0x8EC5, 0x85), (0x8EC6, 0x00), (0x8EC7, 0xA9), (0x8EC8, 0x00), (0x8EC9, 0x65), (0x8ECA, 0x01), (0x8ECB, 0x85), (0x8ECC, 0x01), (0x8ECD, 0xA9), (0x8ECE, 0x3F), (0x8ECF, 0x8D), (0x8ED0, 0x06), (0x8ED1, 0x20), (0x8ED2, 0xA9), (0x8ED3, 0x00), (0x8ED4, 0x8D), (0x8ED5, 0x06), (0x8ED6, 0x20), (0x8ED7, 0x8D), (0x8ED8, 0x06), (0x8ED9, 0x20), (0x8EDA, 0x8D), (0x8EDB, 0x06), (0x8EDC, 0x20), (0x8EDD, 0xAE), (0x8EDE, 0x02), (0x8EDF, 0x20), (0x8EE0, 0xA0), (0x8EE1, 0x00), (0x8EE2, 0xB1), (0x8EE3, 0x00), (0x8EE4, 0xD0), (0x8EE5, 0xAC), (0x8EE6, 0x8D), (0x8EE7, 0x05), (0x8EE8, 0x20), (0x8EE9, 0x8D), (0x8EEA, 0x05), (0x8EEB, 0x20), (0x8EEC, 0x60), (0x8EED, 0x8D), (0x8EEE, 0x00), (0x8EEF, 0x20), (0x8EF0, 0x8D), (0x8EF1, 0x78), (0x8EF2, 0x07), (0x8EF3, 0x60)]

theorem romB_reader : readerBytes.all (fun q => romB q.1 == q.2) = true := by native_decide

theorem rc_of_code {prg : Ram} (h : ∀ a : UInt16, 0x8000 ≤ a → prg (a &&& 0x7FFF) = romB a) : RC prg := by
  have hb := romB_reader
  simp only [readerBytes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60, r61, r62, r63, r64, r65, r66, r67, r68, r69, r70, r71, r72, r73, r74, r75, r76, r77, r78, r79, r80, r81, r82, r83, r84, r85, r86, r87, r88, r89, r90, r91, r92, r93, r94, r95, r96, r97⟩ := hb
  exact ⟨(h 0x8E92 (by decide)).trans r0,
    (h 0x8E93 (by decide)).trans r1,
    (h 0x8E94 (by decide)).trans r2,
    (h 0x8E95 (by decide)).trans r3,
    (h 0x8E96 (by decide)).trans r4,
    (h 0x8E97 (by decide)).trans r5,
    (h 0x8E98 (by decide)).trans r6,
    (h 0x8E99 (by decide)).trans r7,
    (h 0x8E9A (by decide)).trans r8,
    (h 0x8E9B (by decide)).trans r9,
    (h 0x8E9C (by decide)).trans r10,
    (h 0x8E9D (by decide)).trans r11,
    (h 0x8E9E (by decide)).trans r12,
    (h 0x8E9F (by decide)).trans r13,
    (h 0x8EA0 (by decide)).trans r14,
    (h 0x8EA1 (by decide)).trans r15,
    (h 0x8EA2 (by decide)).trans r16,
    (h 0x8EA3 (by decide)).trans r17,
    (h 0x8EA4 (by decide)).trans r18,
    (h 0x8EA5 (by decide)).trans r19,
    (h 0x8EA6 (by decide)).trans r20,
    (h 0x8EA7 (by decide)).trans r21,
    (h 0x8EA8 (by decide)).trans r22,
    (h 0x8EA9 (by decide)).trans r23,
    (h 0x8EAA (by decide)).trans r24,
    (h 0x8EAB (by decide)).trans r25,
    (h 0x8EAC (by decide)).trans r26,
    (h 0x8EAD (by decide)).trans r27,
    (h 0x8EAE (by decide)).trans r28,
    (h 0x8EAF (by decide)).trans r29,
    (h 0x8EB0 (by decide)).trans r30,
    (h 0x8EB1 (by decide)).trans r31,
    (h 0x8EB2 (by decide)).trans r32,
    (h 0x8EB3 (by decide)).trans r33,
    (h 0x8EB4 (by decide)).trans r34,
    (h 0x8EB5 (by decide)).trans r35,
    (h 0x8EB6 (by decide)).trans r36,
    (h 0x8EB7 (by decide)).trans r37,
    (h 0x8EB8 (by decide)).trans r38,
    (h 0x8EB9 (by decide)).trans r39,
    (h 0x8EBA (by decide)).trans r40,
    (h 0x8EBB (by decide)).trans r41,
    (h 0x8EBC (by decide)).trans r42,
    (h 0x8EBD (by decide)).trans r43,
    (h 0x8EBE (by decide)).trans r44,
    (h 0x8EBF (by decide)).trans r45,
    (h 0x8EC0 (by decide)).trans r46,
    (h 0x8EC1 (by decide)).trans r47,
    (h 0x8EC2 (by decide)).trans r48,
    (h 0x8EC3 (by decide)).trans r49,
    (h 0x8EC4 (by decide)).trans r50,
    (h 0x8EC5 (by decide)).trans r51,
    (h 0x8EC6 (by decide)).trans r52,
    (h 0x8EC7 (by decide)).trans r53,
    (h 0x8EC8 (by decide)).trans r54,
    (h 0x8EC9 (by decide)).trans r55,
    (h 0x8ECA (by decide)).trans r56,
    (h 0x8ECB (by decide)).trans r57,
    (h 0x8ECC (by decide)).trans r58,
    (h 0x8ECD (by decide)).trans r59,
    (h 0x8ECE (by decide)).trans r60,
    (h 0x8ECF (by decide)).trans r61,
    (h 0x8ED0 (by decide)).trans r62,
    (h 0x8ED1 (by decide)).trans r63,
    (h 0x8ED2 (by decide)).trans r64,
    (h 0x8ED3 (by decide)).trans r65,
    (h 0x8ED4 (by decide)).trans r66,
    (h 0x8ED5 (by decide)).trans r67,
    (h 0x8ED6 (by decide)).trans r68,
    (h 0x8ED7 (by decide)).trans r69,
    (h 0x8ED8 (by decide)).trans r70,
    (h 0x8ED9 (by decide)).trans r71,
    (h 0x8EDA (by decide)).trans r72,
    (h 0x8EDB (by decide)).trans r73,
    (h 0x8EDC (by decide)).trans r74,
    (h 0x8EDD (by decide)).trans r75,
    (h 0x8EDE (by decide)).trans r76,
    (h 0x8EDF (by decide)).trans r77,
    (h 0x8EE0 (by decide)).trans r78,
    (h 0x8EE1 (by decide)).trans r79,
    (h 0x8EE2 (by decide)).trans r80,
    (h 0x8EE3 (by decide)).trans r81,
    (h 0x8EE4 (by decide)).trans r82,
    (h 0x8EE5 (by decide)).trans r83,
    (h 0x8EE6 (by decide)).trans r84,
    (h 0x8EE7 (by decide)).trans r85,
    (h 0x8EE8 (by decide)).trans r86,
    (h 0x8EE9 (by decide)).trans r87,
    (h 0x8EEA (by decide)).trans r88,
    (h 0x8EEB (by decide)).trans r89,
    (h 0x8EEC (by decide)).trans r90,
    (h 0x8EED (by decide)).trans r91,
    (h 0x8EEE (by decide)).trans r92,
    (h 0x8EEF (by decide)).trans r93,
    (h 0x8EF0 (by decide)).trans r94,
    (h 0x8EF1 (by decide)).trans r95,
    (h 0x8EF2 (by decide)).trans r96,
    (h 0x8EF3 (by decide)).trans r97⟩

set_option hygiene false in
macro "rc" : tactic => `(tactic| (simp only [RC] at hc; obtain ⟨c92, c93, c94, c95, c96, c97, c98, c99, c9A, c9B, c9C, c9D, c9E, c9F, cA0, cA1, cA2, cA3, cA4, cA5, cA6, cA7, cA8, cA9, cAA, cAB, cAC, cAD, cAE, cAF, cB0, cB1, cB2, cB3, cB4, cB5, cB6, cB7, cB8, cB9, cBA, cBB, cBC, cBD, cBE, cBF, cC0, cC1, cC2, cC3, cC4, cC5, cC6, cC7, cC8, cC9, cCA, cCB, cCC, cCD, cCE, cCF, cD0, cD1, cD2, cD3, cD4, cD5, cD6, cD7, cD8, cD9, cDA, cDB, cDC, cDD, cDE, cDF, cE0, cE1, cE2, cE3, cE4, cE5, cE6, cE7, cE8, cE9, cEA, cEB, cEC, cED, cEE, cEF, cF0, cF1, cF2, cF3⟩ := hc))

theorem applyW_nil (ram : Ram) : applyW ram [] = ram := by funext i; rfl

theorem base_split (P : UInt16) : base P.toUInt8 (P >>> 8).toUInt8 = P := by
  unfold base; bv_decide

theorem nz_nz (p a b : UInt8) : nz (nz p a) b = nz p b := by
  simp only [nz, CPU.FN, CPU.FZ]; bv_decide

/-- The reader's PCs, `$8E92`-`$8EF3`. -/
def inReader (a : UInt16) : Bool := 0x8E92 ≤ a && a ≤ 0x8EF3
/-- The same without the loop head `$8EDD`. -/
def inBody (a : UInt16) : Bool := inReader a && a != 0x8EDD

/-- RAM with one byte replaced. -/
def upd (ram : Ram) (a : UInt16) (v : UInt8) : Ram := fun i => if i = a then v else ram i

theorem applyW_cons (ram : Ram) (a : UInt16) (v : UInt8) (l : List (UInt16 × UInt8)) :
    applyW ram ((a, v) :: l) = applyW (upd ram (a &&& 0x7FF) v) l := by
  have e : (fun i => bif i == a &&& 0x7FF then v else ram i) = upd ram (a &&& 0x7FF) v := by
    funext j; unfold upd; by_cases h : j = a &&& 0x7FF <;> simp [h]
  funext i; simp only [applyW]; rw [e]

theorem upd_same (ram : Ram) (a : UInt16) (v : UInt8) : upd ram a v a = v := by simp [upd]
theorem upd_other (ram : Ram) (a b : UInt16) (v : UInt8) (h : b ≠ a) : upd ram a v b = ram b := by simp [upd, h]

theorem nz_4 (q v : UInt8) : nz q v &&& 4 = q &&& 4 := by
  simp only [nz, CPU.FN, CPU.FZ]; cases (v == 0) <;> simp <;> bv_decide

theorem shift_4 (k : Nat) (v p : UInt8) : (shiftFn k v p).2 &&& 4 = p &&& 4 := by
  unfold shiftFn; split <;> simp only [nz_4, CPU.FC] <;> bv_decide
theorem alu_4 (k : Nat) (a m p : UInt8) : (aluFn k a m p).2 &&& 4 = p &&& 4 := by
  unfold aluFn; split <;> simp only [nz_4, CPU.FC, CPU.FV]
  all_goals first | bv_decide | (split <;> split <;> bv_decide) | (split <;> bv_decide)
theorem shift0_fst (v p : UInt8) : (shiftFn 0 v p).1 = v <<< 1 := rfl
theorem shift1_fst (v p : UInt8) : (shiftFn 1 v p).1 = v >>> 1 := rfl
theorem nz_c (p v : UInt8) : nz p v &&& (1 : UInt8) = p &&& 1 := by
  simp only [nz, CPU.FN, CPU.FZ]; cases (v == 0) <;> simp <;> bv_decide
theorem nz_z (p v : UInt8) : (nz p v &&& (2 : UInt8) = 0) ↔ v ≠ 0 := by
  simp only [nz, CPU.FN, CPU.FZ]
  by_cases h : v = 0
  · subst h; simp
  · have : (v == 0) = false := by simpa using h
    simp only [this]; simp [h]
theorem shift0_c (v p : UInt8) : (shiftFn 0 v p).2 &&& (1 : UInt8) = v >>> 7 := by
  simp only [shiftFn, nz_c, CPU.FC]; bv_decide
theorem shift1_c (v p : UInt8) : (shiftFn 1 v p).2 &&& (1 : UInt8) = v &&& 1 := by
  simp only [shiftFn, nz_c, CPU.FC]; bv_decide
theorem alu0_fst (a m p : UInt8) : (aluFn 0 a m p).1 = a ||| m := rfl
theorem alu1_fst (a m p : UInt8) : (aluFn 1 a m p).1 = a &&& m := rfl
theorem alu0_c (a m p : UInt8) : (aluFn 0 a m p).2 &&& (1 : UInt8) = p &&& 1 := by
  simp only [aluFn, nz_c]
theorem alu1_c (a m p : UInt8) : (aluFn 1 a m p).2 &&& (1 : UInt8) = p &&& 1 := by
  simp only [aluFn, nz_c]

set_option hygiene false in
macro "nx" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply nrun_step_trans (by rfl)
  · simp [nxt, pl, b1Of, b2Of, evalS, loOf, hiOf, vOf, hi, rmwAbs, rmwAbsX, decode, ioKind, ioAddrOk, ioOkState,
      accessOk, eval, Mode.size, applyW_nil, ptrAddrs, ptrCells, operandAddr, ea, Plain.memRead, Plain.inRam,
      base_split, relTarget, nz_nz, regOf, Mach.storeOk, nz_i, applyW_cons, upd_same, shift_4, alu_4, shift0_fst,
      shift1_fst, shift0_c, shift1_c, alu0_fst, alu1_fst, alu0_c, alu1_c, nz_c, nz_z, nz_4, or1_4, stack, upd_other, $ls,*]
    try simp [base, Mach.storeOk, Plain.memRead, Plain.inRam, applyW_nil, applyW_cons, upd_same, nz_i, shift_4, alu_4, nz_4, stack, upd_other, $ls,*]
    try exact ⟨rfl, rfl⟩))

theorem or1_4 (p : UInt8) : (p ||| 1) &&& 4 = p &&& 4 := by bv_decide
theorem setc_4 (p : UInt8) : (p &&& ~~~(1 : UInt8) ||| 1) &&& 4 = p &&& 4 := by bv_decide
theorem setc_1 (p : UInt8) : (p &&& ~~~(1 : UInt8) ||| 1) &&& 1 = 1 := by bv_decide

/-- Block 1, `$8EE0`-`$8EA5`: the header's two address bytes to `$2006`, the control byte shifted and pushed,
`$0778 | 4` in A. -/
theorem blk1 (prg : Ram) (hc : RC prg) (a x y p : UInt8) (ram : Ram) (hi : p &&& 4 ≠ 0) (P : UInt16)
    (h0 : ram 0 = P.toUInt8) (h1 : ram 1 = (P >>> 8).toUInt8) (hz : ram P ≠ 0)
    (l0 : P < 8192) (l1 : P &&& 2047 = P) (l2 : P ≤ 7936)
    (m1 : P + 1 < 8192) (m1' : (P + 1) &&& 2047 = P + 1)
    (m2 : P + 2 < 8192) (m2' : (P + 2) &&& 2047 = P + 2) :
    ∃ p' : UInt8, (p' &&& 4 ≠ 0 ∧ p' &&& 1 = ram (P + 2) >>> (7 : UInt8)) ∧
      nrun prg inBody 13 ⟨0x8EE0, a, x, y, 0xFA, p⟩ ram =
        some (⟨0x8EA5, ram 0x778 ||| 4, x, 2, 0xF9, p'⟩, upd ram 0x1FA (ram (P + 2) <<< 1)) := by
  rc
  refine ⟨?w, ?f, ?r⟩
  case r =>
    nx [cE0, cE1, h0, h1]
    nx [cE2, cE3, h0, h1, l0, l1, l2]
    nx [cE4, cE5, hz]
    nx [c92, c93, c94]
    nx [c95]
    nx [c96, c97, h0, h1, m1, m1', l2]
    nx [c98, c99, c9A]
    nx [c9B]
    nx [c9C, c9D, h0, h1, m2, m2', l2]
    nx [c9E]
    nx [c9F]
    nx [cA0, cA1, cA2]
    nx [cA3, cA4]
    rfl
  case f => exact ⟨by simp [alu_4, shift_4, hi, nz_4], by simp only [alu0_c, nz_c, shift0_c]⟩

set_option maxHeartbeats 4000000 in
/-- Block 2a, `$8EA5`-`$8EAC`: bit 2 of the `$2000` value from the control byte's bit 7, `sta $2000`,
`sta $0778`, through `jsr $8EED`. -/
theorem blk2a (prg : Ram) (hc : RC prg) (x c p : UInt8) (ram : Ram) (hi : p &&& 4 ≠ 0)
    (hp : p &&& (1 : UInt8) = c >>> (7 : UInt8)) (h7 : ram 0x778 &&& 0x80 = 0) :
    let w := if c >>> 7 = 0 then (ram 0x778 ||| 4) &&& 0xFB else ram 0x778 ||| 4
    ∃ a' p', p' &&& 4 ≠ 0 ∧
      nrun prg inBody (if c >>> 7 = 0 then 6 else 5) ⟨0x8EA5, ram 0x778 ||| 4, x, 2, 0xF9, p⟩ ram =
        some (⟨0x8EAC, a', x, 2, 0xF9, p'⟩, upd (upd (upd ram 0x1F9 0x8E) 0x1F8 0xAB) 0x778 w) := by
  intro w
  rc
  have w0 : (ram 0x778 ||| 4) &&& 251 &&& 128 = 0 := by revert h7; generalize ram 0x778 = v; bv_decide
  have w1 : (ram 0x778 ||| 4) &&& 128 = 0 := by revert h7; generalize ram 0x778 = v; bv_decide
  by_cases h : c >>> 7 = 0
  · simp only [w, h, ite_true]
    refine ⟨?a, ?w, ?f, ?r⟩
    case r =>
      nx [cA5, cA6, hp, h]
      nx [cA7, cA8]
      nx [cA9, cAA, cAB]
      nx [cED, cEE, cEF, w0]
      nx [cF0, cF1, cF2]
      nx [cF3]
      rfl
    case f => simp [alu_4, hi]
  · simp only [w, h, ite_false]
    refine ⟨?a2, ?w2, ?f2, ?r2⟩
    case r2 =>
      nx [cA5, cA6, hp, h]
      nx [cA9, cAA, cAB]
      nx [cED, cEE, cEF, w1]
      nx [cF0, cF1, cF2]
      nx [cF3]
      rfl
    case f2 => exact hi

set_option maxHeartbeats 4000000 in
/-- Block 2b, `$8EAC`-`$8EB6`: pull the shifted control byte, the repeat bit into C (and `Y = 3` when set),
the length into X. -/
theorem blk2b (prg : Ram) (hc : RC prg) (a x c p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hR : R 0x1FA = c <<< 1) :
    ∃ a' x' p' : UInt8, (p' &&& 4 ≠ 0 ∧ x' = c &&& (0x3F : UInt8) ∧ p' &&& (1 : UInt8) = (c >>> (6 : UInt8)) &&& 1) ∧
      nrun prg inBody (if (c >>> 6) &&& 1 = 0 then 6 else 8) ⟨0x8EAC, a, x, 2, 0xF9, p⟩ R =
        some (⟨0x8EB6, a', x', if (c >>> 6) &&& 1 = 0 then 2 else 3, 0xFA, p'⟩, R) := by
  rc
  have e6 : ((c <<< 1) >>> 7 = 0) ↔ ((c >>> 6) &&& 1 = 0) := by
    constructor <;> intro h <;> revert h <;> bv_decide
  by_cases h : (c >>> 6) &&& 1 = 0
  · have h' : (c <<< 1) >>> 7 = 0 := e6.mpr h
    simp only [h, ite_true]
    refine ⟨?a1, ?x1, ?p1, ?f, ?r⟩
    case r =>
      nx [cAC, hR]
      nx [cAD]
      nx [cAE, cAF, h']
      nx [cB3]
      nx [cB4]
      nx [cB5]
      rfl
    case f =>
      refine ⟨by simp [nz_4, shift_4, hi], by bv_decide, ?_⟩
      simp only [nz_c, shift1_c, shift1_fst, shift0_fst]; revert h; bv_decide
  · have h' : ¬ (c <<< 1) >>> 7 = 0 := fun e => h (e6.mp e)
    simp only [h, ite_false]
    refine ⟨?a2, ?x2, ?p2, ?f2, ?r2⟩
    case r2 =>
      nx [cAC, hR]
      nx [cAD]
      nx [cAE, cAF, h']
      nx [cB0, cB1]
      nx [cB2]
      nx [cB3]
      nx [cB4]
      nx [cB5]
      rfl
    case f2 =>
      refine ⟨by simp [nz_4, shift_4, alu_4, hi], by bv_decide, ?_⟩
      simp only [nz_c, shift1_c, shift1_fst, alu0_fst, shift0_fst]; revert h; bv_decide

set_option maxHeartbeats 4000000 in
/-- One pass of the byte loop `$8EB6`-`$8EBF` without repeat (C clear): `iny`, `lda ($00),y`, `sta $2007`, `dex`. -/
theorem iterN (prg : Ram) (hc : RC prg) (a x y p : UInt8) (R : Ram) (P : UInt16) (hi : p &&& 4 ≠ 0)
    (hp : p &&& (1 : UInt8) = 0) (h0 : R 0 = P.toUInt8) (h1 : R 1 = (P >>> 8).toUInt8) (l2 : P ≤ 7936) :
    ∃ a' p' : UInt8, (p' &&& 4 ≠ 0 ∧ p' &&& (1 : UInt8) = 0) ∧
      nrun prg inBody 6 ⟨0x8EB6, a, x, y, 0xFA, p⟩ R =
        some (⟨if x + 255 = 0 then 0x8EC1 else 0x8EB6, a', x + 255, y + 1, 0xFA, p'⟩, R) := by
  rc
  by_cases hx : x + 255 = 0
  · simp only [hx, ite_true]
    refine ⟨?a1, ?p1, ?f, ?r⟩
    case r =>
      nx [cB6, cB7, hp]
      nx [cB8]
      nx [cB9, cBA, h0, h1, l2]
      nx [cBB, cBC, cBD]
      nx [cBE]
      nx [cBF, cC0, hx]
      rfl
    case f => exact ⟨by simp [nz_4, hi], by simp only [nz_c, hp]⟩
  · simp only [hx, ite_false]
    refine ⟨?a2, ?p2, ?f2, ?r2⟩
    case r2 =>
      nx [cB6, cB7, hp]
      nx [cB8]
      nx [cB9, cBA, h0, h1, l2]
      nx [cBB, cBC, cBD]
      nx [cBE]
      nx [cBF, cC0, hx]
      rfl
    case f2 => exact ⟨by simp [nz_4, hi], by simp only [nz_c, hp]⟩

set_option maxHeartbeats 4000000 in
/-- One pass of the byte loop with repeat (C set): `lda ($00),y`, `sta $2007`, `dex`; Y stays. -/
theorem iterR (prg : Ram) (hc : RC prg) (a x y p : UInt8) (R : Ram) (P : UInt16) (hi : p &&& 4 ≠ 0)
    (hp : p &&& (1 : UInt8) = 1) (h0 : R 0 = P.toUInt8) (h1 : R 1 = (P >>> 8).toUInt8) (l2 : P ≤ 7936) :
    ∃ a' p' : UInt8, (p' &&& 4 ≠ 0 ∧ p' &&& (1 : UInt8) = 1) ∧
      nrun prg inBody 5 ⟨0x8EB6, a, x, y, 0xFA, p⟩ R =
        some (⟨if x + 255 = 0 then 0x8EC1 else 0x8EB6, a', x + 255, y, 0xFA, p'⟩, R) := by
  rc
  by_cases hx : x + 255 = 0
  · simp only [hx, ite_true]
    refine ⟨?a1, ?p1, ?f, ?r⟩
    case r =>
      nx [cB6, cB7, hp]
      nx [cB9, cBA, h0, h1, l2]
      nx [cBB, cBC, cBD]
      nx [cBE]
      nx [cBF, cC0, hx]
      rfl
    case f => exact ⟨by simp [nz_4, hi], by simp only [nz_c, hp]⟩
  · simp only [hx, ite_false]
    refine ⟨?a2, ?p2, ?f2, ?r2⟩
    case r2 =>
      nx [cB6, cB7, hp]
      nx [cB9, cBA, h0, h1, l2]
      nx [cBB, cBC, cBD]
      nx [cBE]
      nx [cBF, cC0, hx]
      rfl
    case f2 => exact ⟨by simp [nz_4, hi], by simp only [nz_c, hp]⟩

theorem u8_pred (x : UInt8) (k : Nat) (h : x.toNat = k + 2) : (x + 255).toNat = k + 1 ∧ x + 255 ≠ 0 := by
  have hl := x.toNat_lt
  have e : (x + 255).toNat = (x.toNat + 255) % 256 := by simp [UInt8.toNat_add]
  refine ⟨by omega, fun h0 => ?_⟩
  have := congrArg UInt8.toNat h0
  simp at this; omega

theorem u8_one (x : UInt8) (h : x.toNat = 1) : x = 1 := by
  have : x = UInt8.ofNat x.toNat := by simp
  rw [this, h]; rfl

/-- The byte loop without repeat: `k + 1` passes, Y advances by X. -/
theorem loopN (prg : Ram) (hc : RC prg) (R : Ram) (P : UInt16)
    (h0 : R 0 = P.toUInt8) (h1 : R 1 = (P >>> 8).toUInt8) (l2 : P ≤ 7936) :
    ∀ (k : Nat) (a x y p : UInt8), x.toNat = k + 1 → p &&& 4 ≠ 0 → p &&& (1 : UInt8) = 0 →
      ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
        nrun prg inBody (6 * (k + 1)) ⟨0x8EB6, a, x, y, 0xFA, p⟩ R = some (⟨0x8EC1, a', 0, y + x, 0xFA, p'⟩, R)
  | 0, a, x, y, p, hx, hi, hp => by
    have e1 := u8_one x hx
    subst e1
    obtain ⟨a', p', ⟨hi', _⟩, hr⟩ := iterN prg hc a 1 y p R P hi hp h0 h1 l2
    exact ⟨a', p', hi', by simpa using hr⟩
  | k + 1, a, x, y, p, hx, hi, hp => by
    obtain ⟨hk, hne⟩ := u8_pred x k hx
    obtain ⟨a1, p1, ⟨hi1, hp1⟩, hr1⟩ := iterN prg hc a x y p R P hi hp h0 h1 l2
    rw [if_neg hne] at hr1
    obtain ⟨a', p', hi', hr⟩ := loopN prg hc R P h0 h1 l2 k a1 (x + 255) (y + 1) p1 hk hi1 hp1
    refine ⟨a', p', hi', ?_⟩
    rw [show 6 * (k + 1 + 1) = 6 + 6 * (k + 1) by omega]
    refine nrun_trans hr1 ?_
    rw [hr, show y + 1 + (x + 255) = y + x by bv_decide]

/-- The byte loop with repeat: `k + 1` passes, Y stays. -/
theorem loopR (prg : Ram) (hc : RC prg) (R : Ram) (P : UInt16)
    (h0 : R 0 = P.toUInt8) (h1 : R 1 = (P >>> 8).toUInt8) (l2 : P ≤ 7936) :
    ∀ (k : Nat) (a x y p : UInt8), x.toNat = k + 1 → p &&& 4 ≠ 0 → p &&& (1 : UInt8) = 1 →
      ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
        nrun prg inBody (5 * (k + 1)) ⟨0x8EB6, a, x, y, 0xFA, p⟩ R = some (⟨0x8EC1, a', 0, y, 0xFA, p'⟩, R)
  | 0, a, x, y, p, hx, hi, hp => by
    have e1 := u8_one x hx
    subst e1
    obtain ⟨a', p', ⟨hi', _⟩, hr⟩ := iterR prg hc a 1 y p R P hi hp h0 h1 l2
    exact ⟨a', p', hi', by simpa using hr⟩
  | k + 1, a, x, y, p, hx, hi, hp => by
    obtain ⟨hk, hne⟩ := u8_pred x k hx
    obtain ⟨a1, p1, ⟨hi1, hp1⟩, hr1⟩ := iterR prg hc a x y p R P hi hp h0 h1 l2
    rw [if_neg hne] at hr1
    obtain ⟨a', p', hi', hr⟩ := loopR prg hc R P h0 h1 l2 k a1 (x + 255) y p1 hk hi1 hp1
    refine ⟨a', p', hi', ?_⟩
    rw [show 5 * (k + 1 + 1) = 5 + 5 * (k + 1) by omega]
    exact nrun_trans hr1 hr

theorem adc_fst (a m q : UInt8) : (aluFn 3 a m q).1 = (a.toUInt16 + m.toUInt16 + (q &&& 1).toUInt16).toUInt8 := rfl
theorem adc_c (a m q : UInt8) : (aluFn 3 a m q).2 &&& (1 : UInt8) =
    if a.toUInt16 + m.toUInt16 + (q &&& 1).toUInt16 > 0xFF then 1 else 0 := by
  simp only [aluFn, nz_c, CPU.FC, CPU.FV]
  by_cases h1 : a.toUInt16 + m.toUInt16 + (q &&& 1).toUInt16 > 255 <;>
  by_cases h2 : (~~~(a ^^^ m) &&& (a ^^^ (a.toUInt16 + m.toUInt16 + (q &&& 1).toUInt16).toUInt8) &&& 128 != 0) = true <;>
  simp only [h1, h2, ↓reduceIte] <;> bv_decide
theorem ptr_add (P : UInt16) (y p : UInt8) :
    (aluFn 3 y P.toUInt8 (nz (p ||| 1) y)).1 = (P + y.toUInt16 + 1).toUInt8 ∧
    (aluFn 3 0 (P >>> 8).toUInt8 (nz (aluFn 3 y P.toUInt8 (nz (p ||| 1) y)).2 0)).1 =
      ((P + y.toUInt16 + 1) >>> 8).toUInt8 := by
  have c1 : (nz (p ||| 1) y) &&& 1 = 1 := by rw [nz_c]; bv_decide
  simp only [adc_fst, nz_c, adc_c]
  constructor
  · bv_decide
  · split <;> bv_decide

set_option maxHeartbeats 4000000 in
/-- Block 3, `$8EC1`-`$8EDD`: the pointer `$00/$01` advanced by `Y + 1`, then `$3F00` to `$2006` and two more
`$2006` writes. -/
theorem blk3 (prg : Ram) (hc : RC prg) (a y p : UInt8) (R : Ram) (P : UInt16) (hi : p &&& 4 ≠ 0)
    (h0 : R 0 = P.toUInt8) (h1 : R 1 = (P >>> 8).toUInt8) :
    ∃ a' x' y' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inBody 13 ⟨0x8EC1, a, 0, y, 0xFA, p⟩ R =
        some (⟨0x8EDD, a', x', y', 0xFA, p'⟩,
          upd (upd R 0 (P + y.toUInt16 + 1).toUInt8) 1 ((P + y.toUInt16 + 1) >>> 8).toUInt8) := by
  rc
  obtain ⟨e0, e1⟩ := ptr_add P y p
  refine ⟨?a1, ?x1, ?y1, ?p1, ?f, ?r⟩
  case r =>
    nx [cC1]
    nx [cC2]
    nx [cC3, cC4]
    nx [cC5, cC6]
    nx [cC7, cC8]
    nx [cC9, cCA]
    nx [cCB, cCC]
    nx [cCD, cCE]
    nx [cCF, cD0, cD1]
    nx [cD2, cD3]
    nx [cD4, cD5, cD6]
    nx [cD7, cD8, cD9]
    nx [cDA, cDB, cDC]
    rw [h0, h1, e0, e1]
    rfl
  case f => simp [nz_4, alu_4, or1_4, hi]

open Smb.Committed in
theorem recSize_u16 (c : UInt8) :
    (recSize c).toUInt16 = if (c >>> 6) &&& 1 = 0 then 3 + (c &&& 0x3F).toUInt16 else 4 := by
  unfold recSize
  have e : (c &&& 0x40 ≠ 0) ↔ ¬ ((c >>> 6) &&& 1 = 0) := by
    constructor <;> intro h <;> intro h' <;> apply h <;> revert h' <;> bv_decide
  by_cases h : (c >>> 6) &&& 1 = 0
  · have : ¬ (c &&& 0x40 ≠ 0) := fun h2 => e.mp h2 h
    simp only [this, h, ite_false, ite_true]
    have hl : (c &&& 0x3F).toNat < 256 := (c &&& 0x3F).toNat_lt
    apply UInt16.toNat_inj.mp
    simp [Nat.toUInt16, UInt16.toNat_add, UInt16.toNat_ofNat]
    try omega
  · have : c &&& 0x40 ≠ 0 := e.mpr h
    simp only [this, h, ite_true, ite_false, ne_eq, not_false_eq_true]
    rfl

/-- The RAM after one record: the stack bytes `$01F8`-`$01FA`, `$0778`, and the pointer `$00/$01`. -/
def recRam (ram : Ram) (P : UInt16) : Ram :=
  let c := ram (P + 2)
  let w := if c >>> 7 = 0 then (ram 0x778 ||| 4) &&& 0xFB else ram 0x778 ||| 4
  let Q := P + (Smb.Committed.recSize c).toUInt16
  upd (upd (upd (upd (upd (upd ram 0x1FA (c <<< 1)) 0x1F9 0x8E) 0x1F8 0xAB) 0x778 w) 0 Q.toUInt8) 1 (Q >>> 8).toUInt8

/-- **The record body on the pure model**, `$8EE0` back to `$8EDD`. -/
theorem body (prg : Ram) (hc : RC prg) (a x y p : UInt8) (ram : Ram) (P : UInt16) (hi : p &&& 4 ≠ 0)
    (h0 : ram 0 = P.toUInt8) (h1 : ram 1 = (P >>> 8).toUInt8) (hP : P ≤ 0x7FD) (hz : ram P ≠ 0)
    (hl : ram (P + 2) &&& 0x3F ≠ 0) (h7 : ram 0x778 &&& 0x80 = 0) :
    ∃ n a' x' y' p', p' &&& 4 ≠ 0 ∧
      nrun prg inBody n ⟨0x8EE0, a, x, y, 0xFA, p⟩ ram = some (⟨0x8EDD, a', x', y', 0xFA, p'⟩, recRam ram P) := by
  have l0 : P < 8192 := by revert hP; bv_decide
  have l1 : P &&& 2047 = P := by revert hP; bv_decide
  have l2 : P ≤ 7936 := by revert hP; bv_decide
  have m1 : P + 1 < 8192 := by revert hP; bv_decide
  have m1' : (P + 1) &&& 2047 = P + 1 := by revert hP; bv_decide
  have m2 : P + 2 < 8192 := by revert hP; bv_decide
  have m2' : (P + 2) &&& 2047 = P + 2 := by revert hP; bv_decide
  generalize hcv : ram (P + 2) = c at hl
  obtain ⟨p1, ⟨hi1, hp1⟩, r1⟩ := blk1 prg hc a x y p ram hi P h0 h1 hz l0 l1 l2 m1 m1' m2 m2'
  rw [hcv] at hp1 r1
  have h7' : upd ram 0x1FA (c <<< 1) 0x778 &&& 0x80 = 0 := by rw [upd_other _ _ _ _ (by decide)]; exact h7
  obtain ⟨a2, p2, hi2, r2⟩ := blk2a prg hc x c p1 (upd ram 0x1FA (c <<< 1)) hi1 hp1 h7'
  try rw [upd_other _ _ _ _ (by decide)] at r2
  generalize hw : (if c >>> 7 = 0 then (ram 0x778 ||| 4) &&& 0xFB else ram 0x778 ||| 4) = w at r2
  generalize hR : upd (upd (upd (upd ram 0x1FA (c <<< 1)) 0x1F9 0x8E) 0x1F8 0xAB) 0x778 w = R at r2
  have hR1 : R 0x1FA = c <<< 1 := by
    rw [← hR]; simp only [upd]; simp
  have hR0 : R 0 = P.toUInt8 := by rw [← hR]; simp only [upd]; simp [h0]
  have hR1' : R 1 = (P >>> 8).toUInt8 := by rw [← hR]; simp only [upd]; simp [h1]
  obtain ⟨a3, x3, p3, ⟨hi3, hx3, hp3⟩, r3⟩ := blk2b prg hc a2 x c p2 R hi2 hR1
  have hlen : (c &&& 0x3F).toNat = ((c &&& 0x3F).toNat - 1) + 1 := by
    have : (c &&& 0x3F).toNat ≠ 0 := fun e => hl (UInt8.toNat_inj.mp (by simpa using e))
    omega
  have hQ : P + (Smb.Committed.recSize c).toUInt16 = P + (if (c >>> 6) &&& 1 = 0 then 2 + x3 else 3).toUInt16 + 1 := by
    rw [recSize_u16, hx3]; split <;> bv_decide
  have hfin : recRam ram P = upd (upd R 0 (P + (if (c >>> 6) &&& 1 = 0 then 2 + x3 else 3).toUInt16 + 1).toUInt8) 1
      ((P + (if (c >>> 6) &&& 1 = 0 then 2 + x3 else 3).toUInt16 + 1) >>> 8).toUInt8 := by
    unfold recRam; simp only []; rw [hcv, hw, hR, hQ]
  rw [hfin]
  by_cases h6 : (c >>> 6) &&& 1 = 0
  · simp only [h6, ite_true] at r3 hp3 ⊢
    obtain ⟨a4, p4, hi4, r4⟩ := loopN prg hc R P hR0 hR1' l2 _ a3 x3 2 p3 (by rw [hx3]; exact hlen) hi3 hp3
    obtain ⟨a5, x5, y5, p5, hi5, r5⟩ := blk3 prg hc a4 (2 + x3) p4 R P hi4 hR0 hR1'
    exact ⟨_, a5, x5, y5, p5, hi5, nrun_trans r1 (nrun_trans r2 (nrun_trans r3 (nrun_trans r4 r5)))⟩
  · simp only [h6, ite_false] at r3 hp3 ⊢
    obtain ⟨a4, p4, hi4, r4⟩ := loopR prg hc R P hR0 hR1' l2 _ a3 x3 3 p3 (by rw [hx3]; exact hlen) hi3
      (by rw [hp3]; revert h6; bv_decide)
    obtain ⟨a5, x5, y5, p5, hi5, r5⟩ := blk3 prg hc a4 3 p4 R P hi4 hR0 hR1'
    exact ⟨_, a5, x5, y5, p5, hi5, nrun_trans r1 (nrun_trans r2 (nrun_trans r3 (nrun_trans r4 r5)))⟩

variable {δ : Type} [Device δ]

set_option maxHeartbeats 4000000 in
/-- **R1: the reader consumes one record, on `Mach δ`, for every device.**

From the record-loop head `$8EDD` (`ldx $2002`), with S = `$FA` (as UpdateScreen runs when called from `$80C3`
with S = `$FC`), with the pointer `$00/$01 = P`, a record header at `P` (`m P ≠ 0`, control byte `c = m (P+2)` with
`c &&& $3F ≠ 0`), and `$0778` below `$80`: the run comes back to `$8EDD` after `n > 0` instructions, every one of
them good (`Good`: ROM, not `$90CC`, not a read-modify-write of `$2000`, NMIs off) and at a reader PC
(`$8E92`-`$8EF3`), never at `$8EDD` in between, and with no `bad` access. RAM is then `recRam ram P`: the
pointer is `P + recSize c`, `$0778` has bit 2 set from bit 7 of `c`, and the stack bytes `$01FA`
(`c <<< 1`), `$01F9` (`$8E`) and `$01F8` (`$AB`) are written; nothing else changes. S is `$FA` again and
the I flag is still set. Both payload forms (bit 6 of `c`) and both increment modes (bit 7) are covered. -/
theorem record_step {prg : Ram} (hc : RC prg) {t : Mach δ} {a x y p : UInt8} {ram : Ram}
    (h : MS prg t ⟨0x8EDD, a, x, y, 0xFA, p⟩ ram) (hi : p &&& 4 ≠ 0) (P : UInt16)
    (h0 : ram 0 = P.toUInt8) (h1 : ram 1 = (P >>> 8).toUInt8) (hP : P ≤ 0x7FD) (hz : ram P ≠ 0)
    (hl : ram (P + 2) &&& 0x3F ≠ 0) (h7 : ram 0x778 &&& 0x80 = 0) :
    ∃ n a' x' y' p', 0 < n ∧ p' &&& 4 ≠ 0 ∧
      MS prg (Mach.run n t) ⟨0x8EDD, a', x', y', 0xFA, p'⟩ (recRam ram P) ∧
      ∀ j, j < n → Good t j ∧ inReader (pcAt t j) = true ∧ (j ≠ 0 → pcAt t j ≠ 0x8EDD) ∧
        (Mach.run j t).p.bad = false := by
  have hc' := hc
  rc
  obtain ⟨v, hm1, g0⟩ := ms_load h (by show (0x8000 : UInt16) ≤ 0x8EDD; decide)
    (by show (0x8EDD : UInt16) ≤ 0xFFF0; decide) (by show (0x8EDD : UInt16) ≠ 0x90CC; decide) hi (by simp [cDD, rmwAbs])
    (by simp [cDD, rmwAbsX]) (by simp [cDD, decode, anyLoad])
    (by simp [cDD, cDE, cDF, decode, loadOkState, base])
  have e : (eval (decode (prg (0x8EDD &&& 0x7FFF))) 0 0 ⟨0x8EDD, a, x, y, 0xFA, p⟩ 0 0 v).regs =
      ⟨0x8EE0, a, v, y, 0xFA, nz p v⟩ := by
    simp [cDD, decode, eval, Mode.size]
  rw [e] at hm1
  obtain ⟨n, a', x', y', p', hi', hr⟩ := body prg hc' a v y (nz p v) ram P (nz_i _ _ hi) h0 h1 hP hz hl h7
  obtain ⟨hmn, hall⟩ := ms_run n hm1 hr
  refine ⟨n + 1, a', x', y', p', Nat.succ_pos _, hi', hmn, fun j hj => ?_⟩
  cases j with
  | zero =>
    refine ⟨g0, ?_, fun h0 => absurd rfl h0, h.bad⟩
    show inReader t.p.regs.pc = true
    rw [h.regs]; rfl
  | succ j =>
    obtain ⟨gj, dj, bj⟩ := hall j (by omega)
    have hpc : pcAt t (j + 1) = pcAt (CPU.step.run t).2 j := by
      rw [show j + 1 = 1 + j by omega, pcAt_add]; rfl
    refine ⟨?_, ?_, fun _ => ?_, bj⟩
    · rw [show j + 1 = 1 + j by omega]; exact (good_add t 1 j).mpr gj
    · rw [hpc]; simp only [inBody, Bool.and_eq_true] at dj; exact dj.1
    · rw [hpc]; simp only [inBody, Bool.and_eq_true, bne_iff_ne] at dj; exact dj.2

open Smb.Committed in
/-- **R1 in `Committed`'s terms.** The pointer at offset `i` of buffer `b ∈ {$301, $341}`, and the bytes there one
`Chain.cons` step (`m (b+i) ≠ 0`, `ctl &&& $3F ≠ 0`): the reader comes back to `$8EDD` with the pointer at offset
`i + recSize ctl`. `i ≤ $400` keeps `b + i + 2` below `$800`; `Committed`'s offsets are at most `lim ≤ 255`. -/
theorem record_chain {prg : Ram} (hc : RC prg) {t : Mach δ} {a x y p : UInt8} {ram : Ram}
    (h : MS prg t ⟨0x8EDD, a, x, y, 0xFA, p⟩ ram) (hi : p &&& 4 ≠ 0) (b : UInt16) (hb : b = 0x301 ∨ b = 0x341)
    (i : Nat) (hil : i ≤ 0x400)
    (h0 : ram 0 = (b + i.toUInt16).toUInt8) (h1 : ram 1 = ((b + i.toUInt16) >>> 8).toUInt8)
    (hz : ram (b + i.toUInt16) ≠ 0) (hl : ram (b + i.toUInt16 + 2) &&& 0x3F ≠ 0) (h7 : ram 0x778 &&& 0x80 = 0) :
    ∃ n a' x' y' p', 0 < n ∧ p' &&& 4 ≠ 0 ∧
      MS prg (Mach.run n t) ⟨0x8EDD, a', x', y', 0xFA, p'⟩ (recRam ram (b + i.toUInt16)) ∧
      recRam ram (b + i.toUInt16) 0 = (b + (i + recSize (ram (b + i.toUInt16 + 2))).toUInt16).toUInt8 ∧
      recRam ram (b + i.toUInt16) 1 = ((b + (i + recSize (ram (b + i.toUInt16 + 2))).toUInt16) >>> 8).toUInt8 ∧
      ∀ j, j < n → Good t j ∧ inReader (pcAt t j) = true ∧ (j ≠ 0 → pcAt t j ≠ 0x8EDD) ∧
        (Mach.run j t).p.bad = false := by
  have hiu : i.toUInt16 ≤ 0x400 := by rw [UInt16.le_iff_toNat_le]; simp; omega
  have hP : b + i.toUInt16 ≤ 0x7FD := by rcases hb with rfl | rfl <;> (revert hiu; bv_decide)
  obtain ⟨n, a', x', y', p', hn, hi', hm, hall⟩ := record_step hc h hi (b + i.toUInt16) h0 h1 hP hz hl h7
  have hadd : (i + recSize (ram (b + i.toUInt16 + 2))).toUInt16 = i.toUInt16 + (recSize (ram (b + i.toUInt16 + 2))).toUInt16 := by
    apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]
  refine ⟨n, a', x', y', p', hn, hi', hm, ?_, ?_, hall⟩
  · simp only [recRam, upd]; simp [hadd, UInt16.add_assoc]
  · simp only [recRam, upd]; simp [hadd, UInt16.add_assoc]

/-- For R2: `$0778` stays below `$80` across a record. -/
theorem recRam_778 (ram : Ram) (P : UInt16) (h7 : ram 0x778 &&& 0x80 = 0) : recRam ram P 0x778 &&& 0x80 = 0 := by
  simp only [recRam, upd]
  simp only [show (0x778 : UInt16) ≠ 1 by decide, show (0x778 : UInt16) ≠ 0 by decide, ite_true, ite_false]
  revert h7; generalize ram 0x778 = v; generalize ram (P + 2) = c
  intro h7; split <;> bv_decide

/-- For R2: a record changes no RAM byte besides `$00`, `$01`, `$0778` and `$01F8`-`$01FA`. -/
theorem recRam_frame (ram : Ram) (P i : UInt16) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 0x778) (h3 : i ≠ 0x1F8)
    (h4 : i ≠ 0x1F9) (h5 : i ≠ 0x1FA) : recRam ram P i = ram i := by
  simp only [recRam, upd, h0, h1, h2, h3, h4, h5, ite_false]

end Smb.Sim.Reader
