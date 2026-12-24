import Smb.Sim.Writer.ColorCode
import Smb.Sim.Writer.StatusRun

/-!
# W4 (`ColorRotation`): the whole call from `$AF38` on the pure model

`crRun`: from the `jsr` at `$AF38` with `S = $F9`, the run returns to `$AF3B` with `S = $F9`. It either changes only
the return-address cells `$1F8`/`$1F9` (not this frame: `$09 &&& 7 ≠ 0`; or no room: `$0300 ≥ $31`), or it writes
the palette record at `o = $0300` (`CRRec`): header `$3F` at `$301 + o`, `ctl = 4` at `$303 + o`, four payload bytes,
the terminator 0 at `$308 + o`, and `$0300 := o + 7`. Then it also changes `$00` and `$06D4`.
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

/-- The palette record at `o = R $0300`. -/
def CRRec (R R' : Ram) : Prop :=
  R 0x300 < 0x31 ∧ R' 0x300 = R 0x300 + 7 ∧ R' (0x301 + (R 0x300).toUInt16) = 0x3F ∧
    R' (0x303 + (R 0x300).toUInt16) = 4 ∧ R' (0x308 + (R 0x300).toUInt16) = 0 ∧
    ∀ b : UInt16, b ≠ 0 → b ≠ 0x6D4 → b ≠ 0x300 → b ≠ 0x1F8 → b ≠ 0x1F9 →
      (b.toNat < 0x301 + (R 0x300).toNat ∨ 0x308 + (R 0x300).toNat < b.toNat) → R' b = R b

/-- What the call does: nothing but the return address, or the record. -/
def CROut (R R' : Ram) : Prop := (∀ b : UInt16, b ≠ 0x1F8 → b ≠ 0x1F9 → R' b = R b) ∨ CRRec R R'

theorem iterC' (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hy : ¬ 8 ≤ Y + 1)
    (A : UInt16) (hA : A = 769 + X.toUInt16) (X' Y' : UInt8) (hX : X' = X + 1) (hY : Y' = Y + 1) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x89EF, a, X, Y, s, p⟩ R =
        some (⟨0x89EF, prg (0x89C9 + Y.toUInt16 &&& 32767), X', Y', s, p'⟩, upd R A (prg (0x89C9 + Y.toUInt16 &&& 32767))) := by
  subst hA hX hY; exact iterC prg hc a X Y s p R hi hy

theorem iterC7' (prg : Ram) (hc : CR prg) (a X s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (A : UInt16) (hA : A = 769 + X.toUInt16) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x89EF, a, X, 7, s, p⟩ R = some (⟨0x89FB, 0, X + 1, 8, s, p'⟩, upd R A 0) := by
  subst hA; exact iterC7 prg hc a X s p R hi

theorem iterP' (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hn : (R 0 - 1) &&& 128 = 0) (A : UInt16) (hA : A = 772 + X.toUInt16) (X' : UInt8) (hX : X' = X + 1) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x8A08, a, X, Y, s, p⟩ R =
        some (⟨0x8A08, prg ((0x89D1 : UInt16) + Y.toUInt16 &&& 32767), X', Y + 1, s, p'⟩,
          upd (upd R A (prg ((0x89D1 : UInt16) + Y.toUInt16 &&& 32767))) 0 (R 0 - 1)) := by
  subst hA hX; exact iterP prg hc a X Y s p R hi hn

theorem iterP0' (prg : Ram) (hc : CR prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (hn : ¬ (R 0 - 1) &&& 128 = 0) (A : UInt16) (hA : A = 772 + X.toUInt16) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 6 ⟨0x8A08, a, X, Y, s, p⟩ R =
        some (⟨0x8A14, prg ((0x89D1 : UInt16) + Y.toUInt16 &&& 32767), X + 1, Y + 1, s, p'⟩,
          upd (upd R A (prg ((0x89D1 : UInt16) + Y.toUInt16 &&& 32767))) 0 (R 0 - 1)) := by
  subst hA; exact iterP0 prg hc a X Y s p R hi hn

theorem cB3' (prg : Ram) (hc : CR prg) (a X Y s p o : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : R 0x300 = o) :
    ∃ p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 7 ⟨0x89FB, a, X, Y, s, p⟩ R =
        some (⟨0x8A08, R 0x74E <<< 1 <<< 1, o, R 0x74E <<< 1 <<< 1, s, p'⟩, upd R 0 3) := by
  rw [← hx]; exact cB3 prg hc a X Y s p R hi

theorem cB4' (prg : Ram) (hc : CR prg) (a X Y s p o : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) (hx : R 0x300 = o) :
    ∃ a' p' : UInt8, p' &&& 4 ≠ 0 ∧
      nrun prg inCR 8 ⟨0x8A14, a, X, Y, s, p⟩ R =
        some (⟨0x8A29, a', o, R 0x6D4, s, p'⟩,
          upd (upd R (0x305 + o.toUInt16) (prg (0x89C3 + (R 0x6D4).toUInt16 &&& 32767))) 768 (o + 7)) := by
  rw [← hx]; exact cB4 prg hc a X Y s p R hi

/-- `c + o` with `c` at most `$700`: no wrap. -/
theorem an (c : UInt16) (o : UInt8) (hc : c.toNat ≤ 0x700) : (c + o.toUInt16).toNat = c.toNat + o.toNat := by
  have := UInt8.toNat_lt o
  simp [UInt16.toNat_add]; omega

theorem ao_eq (c1 c2 : UInt16) (o : UInt8) : (c1 + o.toUInt16 = c2 + o.toUInt16) ↔ c1 = c2 := by
  constructor
  · intro h; revert h; bv_decide
  · intro h; rw [h]

theorem ao_k (c k : UInt16) (o : UInt8) (hk : k < c) (hc : c ≤ 0x700) : (c + o.toUInt16 = k) ↔ False := by
  simp only [iff_false]; revert hk hc; bv_decide

theorem k_ao (c k : UInt16) (o : UInt8) (hk : k < c) (hc : c ≤ 0x700) : (k = c + o.toUInt16) ↔ False := by
  simp only [iff_false]; revert hk hc; bv_decide

theorem ao_6d4 (c : UInt16) (o : UInt8) (ho : o < 0x31) (hc : c ≤ 0x308) : (c + o.toUInt16 = 0x6D4) ↔ False := by
  simp only [iff_false]; revert ho hc; bv_decide

/-- The RAM after the `jsr`. -/
def jsrRam (R : Ram) : Ram := upd (upd R 0x1F9 0xAF) 0x1F8 0x3A

set_option maxHeartbeats 8000000 in
/-- **The write path**: this frame (`$09 &&& 7 = 0`) and room (`$0300 < $31`). -/
theorem crWrite (prg : Ram) (hcr : CR prg) (hcj : CJ prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (h9 : R 9 &&& 7 = 0) (hno : ¬ 0x31 ≤ R 0x300) :
    ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧
      nrun prg inCR N ⟨0xAF38, a, X, Y, 0xF9, p⟩ R = some (⟨0xAF3B, a', x', y', 0xF9, p'⟩, R') ∧ CRRec R R' := by
  generalize hoo : R 0x300 = o at hno
  have ho : o < 0x31 := by revert hno; bv_decide
  have q9 : jsrRam R 9 = R 9 := by simp [jsrRam, upd]
  have q300 : jsrRam R 0x300 = o := by simp [jsrRam, upd, hoo]
  have e1 := cJsr prg hcj a X Y p R hi
  obtain ⟨p1, hi1, e2⟩ := cB0z prg hcr a X Y 0xF7 p (jsrRam R) hi (by rw [q9]; exact h9)
  obtain ⟨p2, hi2, e3⟩ := cB1lo prg hcr 0 X Y 0xF7 p1 (jsrRam R) hi1 (by rw [q300]; exact hno)
  rw [q300] at e3
  -- the header copy
  obtain ⟨p3, hi3, c0⟩ := iterC' prg hcr 0 o 0 0xF7 p2 (jsrRam R) hi2 (by decide)
    (0x301 + o.toUInt16) rfl (o + 1) 1 rfl rfl
  obtain ⟨p4, hi4, c1⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767)) (o + 1) 1 0xF7 p3 (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) hi3 (by decide)
    (0x302 + o.toUInt16) (by revert ho; bv_decide) (o + 2) 2 (by bv_decide) rfl
  obtain ⟨p5, hi5, c2⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767)) (o + 2) 2 0xF7 p4 (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) hi4 (by decide)
    (0x303 + o.toUInt16) (by revert ho; bv_decide) (o + 3) 3 (by bv_decide) rfl
  obtain ⟨p6, hi6, c3⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767)) (o + 3) 3 0xF7 p5 (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) hi5 (by decide)
    (0x304 + o.toUInt16) (by revert ho; bv_decide) (o + 4) 4 (by bv_decide) rfl
  obtain ⟨p7, hi7, c4⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767)) (o + 4) 4 0xF7 p6 (upd (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) (0x304 + o.toUInt16) (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767))) hi6 (by decide)
    (0x305 + o.toUInt16) (by revert ho; bv_decide) (o + 5) 5 (by bv_decide) rfl
  obtain ⟨p8, hi8, c5⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (4 : UInt8).toUInt16 &&& 32767)) (o + 5) 5 0xF7 p7 (upd (upd (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) (0x304 + o.toUInt16) (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767))) (0x305 + o.toUInt16) (prg ((0x89C9 : UInt16) + (4 : UInt8).toUInt16 &&& 32767))) hi7 (by decide)
    (0x306 + o.toUInt16) (by revert ho; bv_decide) (o + 6) 6 (by bv_decide) rfl
  obtain ⟨p9, hi9, c6⟩ := iterC' prg hcr (prg ((0x89C9 : UInt16) + (5 : UInt8).toUInt16 &&& 32767)) (o + 6) 6 0xF7 p8 (upd (upd (upd (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) (0x304 + o.toUInt16) (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767))) (0x305 + o.toUInt16) (prg ((0x89C9 : UInt16) + (4 : UInt8).toUInt16 &&& 32767))) (0x306 + o.toUInt16) (prg ((0x89C9 : UInt16) + (5 : UInt8).toUInt16 &&& 32767))) hi8 (by decide)
    (0x307 + o.toUInt16) (by revert ho; bv_decide) (o + 7) 7 (by bv_decide) rfl
  obtain ⟨p10, hi10, c7⟩ := iterC7' prg hcr (prg ((0x89C9 : UInt16) + (6 : UInt8).toUInt16 &&& 32767)) (o + 7) 0xF7 p9 (upd (upd (upd (upd (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) (0x304 + o.toUInt16) (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767))) (0x305 + o.toUInt16) (prg ((0x89C9 : UInt16) + (4 : UInt8).toUInt16 &&& 32767))) (0x306 + o.toUInt16) (prg ((0x89C9 : UInt16) + (5 : UInt8).toUInt16 &&& 32767))) (0x307 + o.toUInt16) (prg ((0x89C9 : UInt16) + (6 : UInt8).toUInt16 &&& 32767))) hi9
    (0x308 + o.toUInt16) (by revert ho; bv_decide)
  generalize hR1 : (upd (upd (upd (upd (upd (upd (upd (upd (jsrRam R) (0x301 + o.toUInt16) (prg ((0x89C9 : UInt16) + (0 : UInt8).toUInt16 &&& 32767))) (0x302 + o.toUInt16) (prg ((0x89C9 : UInt16) + (1 : UInt8).toUInt16 &&& 32767))) (0x303 + o.toUInt16) (prg ((0x89C9 : UInt16) + (2 : UInt8).toUInt16 &&& 32767))) (0x304 + o.toUInt16) (prg ((0x89C9 : UInt16) + (3 : UInt8).toUInt16 &&& 32767))) (0x305 + o.toUInt16) (prg ((0x89C9 : UInt16) + (4 : UInt8).toUInt16 &&& 32767))) (0x306 + o.toUInt16) (prg ((0x89C9 : UInt16) + (5 : UInt8).toUInt16 &&& 32767))) (0x307 + o.toUInt16) (prg ((0x89C9 : UInt16) + (6 : UInt8).toUInt16 &&& 32767))) (0x308 + o.toUInt16) 0) = R1 at c7
  have x1 : R1 0x300 = o := by
    rw [← hR1]; simp [upd, jsrRam, hoo, k_ao]
  obtain ⟨p11, hi11, d0⟩ := cB3' prg hcr 0 (o + 7 + 1) 8 0xF7 p10 o R1 hi10 x1
  obtain ⟨p12, hi12, d1⟩ := iterP' prg hcr (R1 0x74E <<< 1 <<< 1) o (R1 0x74E <<< 1 <<< 1) 0xF7 p11 (upd R1 0 3) hi11
    (by simp [upd]) (0x304 + o.toUInt16) rfl (o + 1) (by bv_decide)
  obtain ⟨p13, hi13, d2⟩ := iterP' prg hcr (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767)) (o + 1) ((R1 0x74E <<< 1 <<< 1) + 1) 0xF7 p12 (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) hi12
    (by simp [upd]) (0x305 + o.toUInt16) (by revert ho; bv_decide) (o + 2) (by bv_decide)
  obtain ⟨p14, hi14, d3⟩ := iterP' prg hcr (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767)) (o + 2) (((R1 0x74E <<< 1 <<< 1) + 1) + 1) 0xF7 p13 (upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) hi13
    (by simp [upd]) (0x306 + o.toUInt16) (by revert ho; bv_decide) (o + 3) (by bv_decide)
  obtain ⟨p15, hi15, d4⟩ := iterP0' prg hcr (prg ((0x89D1 : UInt16) + (((R1 0x74E <<< 1 <<< 1) + 1) + 1).toUInt16 &&& 32767)) (o + 3) ((((R1 0x74E <<< 1 <<< 1) + 1) + 1) + 1) 0xF7 p14 (upd (upd (upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) (0x306 + o.toUInt16) (prg ((0x89D1 : UInt16) + (((R1 0x74E <<< 1 <<< 1) + 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) 0 - 1)) hi14
    (by simp [upd]) (0x307 + o.toUInt16) (by revert ho; bv_decide)
  generalize hR3 : (upd (upd (upd (upd (upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) (0x306 + o.toUInt16) (prg ((0x89D1 : UInt16) + (((R1 0x74E <<< 1 <<< 1) + 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) 0 - 1)) (0x307 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((((R1 0x74E <<< 1 <<< 1) + 1) + 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) (0x306 + o.toUInt16) (prg ((0x89D1 : UInt16) + (((R1 0x74E <<< 1 <<< 1) + 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) (0x305 + o.toUInt16) (prg ((0x89D1 : UInt16) + ((R1 0x74E <<< 1 <<< 1) + 1).toUInt16 &&& 32767))) 0 ((upd (upd (upd R1 0 3) (0x304 + o.toUInt16) (prg ((0x89D1 : UInt16) + (R1 0x74E <<< 1 <<< 1).toUInt16 &&& 32767))) 0 ((upd R1 0 3) 0 - 1)) 0 - 1)) 0 - 1)) 0 - 1)) = R3 at d4
  have x3 : R3 0x300 = o := by
    rw [← hR3]; simp [upd, k_ao, x1]
  obtain ⟨a16, p16, hi16, d5⟩ := cB4' prg hcr (prg ((0x89D1 : UInt16) + ((((R1 0x74E <<< 1 <<< 1) + 1) + 1) + 1).toUInt16 &&& 32767)) (o + 3 + 1) (((((R1 0x74E <<< 1 <<< 1) + 1) + 1) + 1) + 1) 0xF7 p15 o R3 hi15 x3
  generalize hR4 : upd (upd R3 (0x305 + o.toUInt16) (prg (0x89C3 + (R3 0x6D4).toUInt16 &&& 32767))) 768 (o + 7) = R4 at d5
  have hc := hcr
  cr
  have oN : o.toNat < 0x31 := by have := UInt8.lt_iff_toNat_lt.mp ho; simpa using this
  have f300 : R4 0x300 = o + 7 := by rw [← hR4]; simp [upd]
  have fH : R4 (0x301 + o.toUInt16) = 0x3F := by
    rw [← hR4, ← hR3, ← hR1]; simp [upd, ao_eq, ao_k, k_ao, ao_6d4 _ _ ho, c89C9]
  have fC : R4 (0x303 + o.toUInt16) = 4 := by
    rw [← hR4, ← hR3, ← hR1]; simp [upd, ao_eq, ao_k, k_ao, ao_6d4 _ _ ho, c89CB]
  have fT : R4 (0x308 + o.toUInt16) = 0 := by
    rw [← hR4, ← hR3, ← hR1]; simp [upd, ao_eq, ao_k, k_ao, ao_6d4 _ _ ho]
  have fS : R4 0x1F8 = 0x3A ∧ R4 0x1F9 = 0xAF := by
    rw [← hR4, ← hR3, ← hR1]; simp [upd, ao_eq, ao_k, k_ao, jsrRam]
  have fF : ∀ b : UInt16, b ≠ 0 → b ≠ 0x6D4 → b ≠ 0x300 → b ≠ 0x1F8 → b ≠ 0x1F9 →
      (b.toNat < 0x301 + o.toNat ∨ 0x308 + o.toNat < b.toNat) → R4 b = R b := by
    intro b b0 b6 b3 b8 b9 hb
    have nb : ∀ c : UInt16, 0x301 ≤ c.toNat → c.toNat ≤ 0x308 → b ≠ c + o.toUInt16 := fun c h1 h2 =>
      ne_of_nat (by rw [an c o (by omega)]; omega)
    rw [← hR4, ← hR3, ← hR1]
    simp only [upd, jsrRam, nb 0x301 (by decide) (by decide), nb 0x302 (by decide) (by decide),
      nb 0x303 (by decide) (by decide), nb 0x304 (by decide) (by decide), nb 0x305 (by decide) (by decide),
      nb 0x306 (by decide) (by decide), nb 0x307 (by decide) (by decide), nb 0x308 (by decide) (by decide),
      b0, b6, b3, b8, b9, if_false]
  have hrec : ∀ R5 : Ram, (∀ b, b ≠ 0x6D4 → R5 b = R4 b) → CRRec R R5 := by
    intro R5 h5
    have k301 : (0x301 : UInt16) + o.toUInt16 ≠ 0x6D4 := by revert ho; bv_decide
    have k303 : (0x303 : UInt16) + o.toUInt16 ≠ 0x6D4 := by revert ho; bv_decide
    have k308 : (0x308 : UInt16) + o.toUInt16 ≠ 0x6D4 := by revert ho; bv_decide
    refine ⟨by rw [hoo]; exact ho, by rw [h5 _ (by decide), f300, hoo], by rw [hoo, h5 _ k301, fH],
      by rw [hoo, h5 _ k303, fC], by rw [hoo, h5 _ k308, fT], fun b b0 b6 b3 b8 b9 hb => ?_⟩
    rw [h5 _ b6]; rw [hoo] at hb; exact fF b b0 b6 b3 b8 b9 hb
  by_cases h6 : R4 0x6D4 + 1 ≥ 6
  · obtain ⟨p17, hi17, d6⟩ := cB5hi prg hcr a16 o (R3 0x6D4) 0xF7 p16 R4 hi16 h6
    have d7 := cRts prg hcr 0 o (R3 0x6D4) p17 (upd (upd R4 0x6D4 (R4 0x6D4 + 1)) 0x6D4 0) hi17
      (by simp [upd, fS.1]) (by simp [upd, fS.2])
    refine ⟨_, _, _, _, _, _, hi17, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans c0 (nrun_trans c1
      (nrun_trans c2 (nrun_trans c3 (nrun_trans c4 (nrun_trans c5 (nrun_trans c6 (nrun_trans c7 (nrun_trans d0
      (nrun_trans d1 (nrun_trans d2 (nrun_trans d3 (nrun_trans d4 (nrun_trans d5 (nrun_trans d6 d7))))))))))))))))),
      hrec _ (fun b hb => by simp [upd, hb])⟩
  · obtain ⟨p17, hi17, d6⟩ := cB5lo prg hcr a16 o (R3 0x6D4) 0xF7 p16 R4 hi16 h6
    have d7 := cRts prg hcr (R4 0x6D4 + 1) o (R3 0x6D4) p17 (upd R4 0x6D4 (R4 0x6D4 + 1)) hi17
      (by simp [upd, fS.1]) (by simp [upd, fS.2])
    refine ⟨_, _, _, _, _, _, hi17, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 (nrun_trans c0 (nrun_trans c1
      (nrun_trans c2 (nrun_trans c3 (nrun_trans c4 (nrun_trans c5 (nrun_trans c6 (nrun_trans c7 (nrun_trans d0
      (nrun_trans d1 (nrun_trans d2 (nrun_trans d3 (nrun_trans d4 (nrun_trans d5 (nrun_trans d6 d7))))))))))))))))),
      hrec _ (fun b hb => by simp [upd, hb])⟩

end Smb.Sim.Reader

namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

theorem jsrRam_frame (R : Ram) : ∀ b : UInt16, b ≠ 0x1F8 → b ≠ 0x1F9 → jsrRam R b = R b := by
  intro b h1 h2; simp [jsrRam, upd, h1, h2]

/-- **`ColorRotation` from the `jsr` at `$AF38`**, every path. -/
theorem crRun (prg : Ram) (hcr : CR prg) (hcj : CJ prg) (a X Y p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0) :
    ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧
      nrun prg inCR N ⟨0xAF38, a, X, Y, 0xF9, p⟩ R = some (⟨0xAF3B, a', x', y', 0xF9, p'⟩, R') ∧ CROut R R' := by
  have e1 := cJsr prg hcj a X Y p R hi
  have s8 : jsrRam R 0x1F8 = 0x3A := by simp [jsrRam, upd]
  have s9 : jsrRam R 0x1F9 = 0xAF := by simp [jsrRam, upd]
  have q9 : jsrRam R 9 = R 9 := by simp [jsrRam, upd]
  have q300 : jsrRam R 0x300 = R 0x300 := by simp [jsrRam, upd]
  by_cases h9 : R 9 &&& 7 = 0
  · by_cases hno : 0x31 ≤ R 0x300
    · obtain ⟨p1, hi1, e2⟩ := cB0z prg hcr a X Y 0xF7 p (jsrRam R) hi (by rw [q9]; exact h9)
      obtain ⟨p2, hi2, e3⟩ := cB1hi prg hcr 0 X Y 0xF7 p1 (jsrRam R) hi1 (by rw [q300]; exact hno)
      have e4 := cRts prg hcr 0 (jsrRam R 0x300) Y p2 (jsrRam R) hi2 s8 s9
      exact ⟨_, _, _, _, _, _, hi2, nrun_trans e1 (nrun_trans e2 (nrun_trans e3 e4)), Or.inl (jsrRam_frame R)⟩
    · obtain ⟨N, a', x', y', p', R', hi', hr, hrec⟩ := crWrite prg hcr hcj a X Y p R hi h9 hno
      exact ⟨N, a', x', y', p', R', hi', hr, Or.inr hrec⟩
  · obtain ⟨p1, hi1, e2⟩ := cB0nz prg hcr a X Y 0xF7 p (jsrRam R) hi (by rw [q9]; exact h9)
    have e4 := cRts prg hcr (jsrRam R 9 &&& 7) X Y p1 (jsrRam R) hi1 s8 s9
    exact ⟨_, _, _, _, _, _, hi1, nrun_trans e1 (nrun_trans e2 e4), Or.inl (jsrRam_frame R)⟩

/-- Buffer 2 with `lim2 ≤ $390` reads only `$0340`-`$06D3` (its chain ends at `$341 + lim2` at most). -/
theorem buf2_keep_lo {lim2 : Nat} {x y : Ram} (hl : lim2 ≤ 0x390)
    (h : ∀ a : UInt16, 0x340 ≤ a.toNat → a.toNat ≤ 0x6D3 → y a = x a)
    (hx : Smb.Committed.Buf2 lim2 x) : Smb.Committed.Buf2 lim2 y := by
  obtain ⟨n, ch, hle, h40⟩ := hx
  have e : y 0x340 = x 0x340 := h _ (by decide) (by decide)
  refine ⟨n, chain_congr ch (fun j _ hj => ?_), hle, by rw [e]; exact h40⟩
  have hn : ((0x341 : UInt16) + j.toUInt16).toNat = 0x341 + j := by simp [UInt16.toNat_add]; omega
  exact h _ (by rw [hn]; omega) (by rw [hn]; omega)

/-- `committed_append1` with buffer 2 read only up to `$06D3` (`lim2 ≤ $390`). -/
theorem committed_append1' {lim1 lim2 : Nat} {x y : Ram} (hx : Smb.Committed.Committed lim1 lim2 x)
    (hl2 : lim2 ≤ 0x390)
    (h0 : y (0x301 + (x 0x300).toNat.toUInt16) ≠ 0)
    (hl : y (0x301 + (x 0x300).toNat.toUInt16 + 2) &&& 0x3F ≠ 0)
    (ht : y (0x301 + ((x 0x300).toNat + Smb.Committed.recSize (y (0x301 + (x 0x300).toNat.toUInt16 + 2))).toUInt16) = 0)
    (hoff : (y 0x300).toNat = (x 0x300).toNat + Smb.Committed.recSize (y (0x301 + (x 0x300).toNat.toUInt16 + 2)))
    (hlim : (y 0x300).toNat ≤ lim1)
    (hfr1 : ∀ j, j < (x 0x300).toNat → y (0x301 + j.toUInt16) = x (0x301 + j.toUInt16))
    (hfr2 : ∀ a : UInt16, 0x340 ≤ a.toNat → a.toNat ≤ 0x6D3 → y a = x a) : Smb.Committed.Committed lim1 lim2 y := by
  obtain ⟨⟨ch, -⟩, b2⟩ := hx
  refine ⟨⟨?_, hlim⟩, buf2_keep_lo hl2 hfr2 b2⟩
  rw [hoff]
  exact chain_extend ch (fun j _ hj => hfr1 j hj) h0 hl ht

/-- **The palette record keeps both buffers committed**, given that the new offset is within `lim1 ≤ $3E`. -/
theorem committed_cr {lim1 lim2 : Nat} {R R' : Ram} (hx : Smb.Committed.Committed lim1 lim2 R)
    (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x390) (hw : CROut R R') (hlim : (R' 0x300).toNat ≤ lim1) :
    Smb.Committed.Committed lim1 lim2 R' := by
  rcases hw with hn | ⟨ho, e300, eH, eL, eT, hfr⟩
  · have hk : ∀ b : UInt16, 0x300 ≤ b → b ≤ 0x743 → R' b = R b := fun b h1 _ => hn b (ne_of_nat (by
      have := UInt16.le_iff_toNat_le.mp h1; simp at this ⊢; omega)) (ne_of_nat (by
      have := UInt16.le_iff_toNat_le.mp h1; simp at this ⊢; omega))
    exact ⟨buf1_keep (by omega) hk hx.1, buf2_keep (by omega) hk hx.2⟩
  · generalize hoo : R 0x300 = o at ho e300 eH eL eT hfr
    have oN : o.toNat < 0x31 := by have := UInt8.lt_iff_toNat_lt.mp ho; simpa using this
    have hoff : (R' 0x300).toNat = o.toNat + 7 := by rw [e300]; simp [UInt8.toNat_add]; omega
    have a3 : (0x301 : UInt16) + o.toNat.toUInt16 + 2 = 0x303 + o.toUInt16 := by
      rw [u8_u16]; apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]; omega
    have eL' : R' ((0x301 : UInt16) + o.toNat.toUInt16 + 2) = 4 := by rw [a3]; exact eL
    have hrs : Smb.Committed.recSize 4 = 7 := by decide
    refine committed_append1' (x := R) hx hl2 ?_ ?_ ?_ ?_ hlim ?_ ?_
    · rw [hoo, u8_u16, eH]; decide
    · rw [hoo, eL']; decide
    · rw [hoo, eL', hrs]
      have : (0x301 : UInt16) + (o.toNat + 7).toUInt16 = 0x308 + o.toUInt16 := by
        apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]; omega
      rw [this]; exact eT
    · simp only [hoo, eL', hrs, hoff]
    · intro j hj
      rw [hoo] at hj
      have hn : ((0x301 : UInt16) + j.toUInt16).toNat = 0x301 + j := by simp [UInt16.toNat_add]; omega
      exact hfr _ (ne_of_nat (by rw [hn]; simp)) (ne_of_nat (by rw [hn]; simp; omega))
        (ne_of_nat (by rw [hn]; simp; omega)) (ne_of_nat (by rw [hn]; simp; omega)) (ne_of_nat (by rw [hn]; simp; omega))
        (by rw [hn]; omega)
    · intro b hb1 h2
      exact hfr b (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega))
        (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (by omega)

end Smb.Sim.Reader
