import Smb.Sim.Writer.StatusCode
import Smb.Sim.Reader.Append

/-!
# W6 composed: `OutputNumbers` (`$8F11`) and `PrintStatusBarNumbers` (`$8F06`) on the pure step model
-/
namespace Smb.Sim.Reader
open Smb Smb.Abs Smb.Plan Smb.Hardware Smb.Mach Smb.Sim

theorem u8_succ (X : UInt8) (h : X.toNat < 255) : (X + 1).toNat = X.toNat + 1 := by
  simp [UInt8.toNat_add]; omega

theorem a16 (c : UInt16) (X : UInt8) (h : c.toNat + 255 < 65536) : (c + X.toUInt16).toNat = c.toNat + X.toNat := by
  have := X.toNat_lt
  simp [UInt16.toNat_add]; omega

theorem toU8_succ (X : UInt8) (k : Nat) : X + 1 + (k + 1).toUInt8 = X + (k + 1 + 1).toUInt8 := by
  apply UInt8.toNat_inj.mp; simp [UInt8.toNat_add]; omega

/-- **The digit loop**, `k + 1` passes: X and Y advance by `k + 1`, `$03` ends at 0, and only `$03` and
`$0304 + X` .. `$0304 + X + k` are written. -/
theorem loopW (prg : Ram) (hc : WC prg) (s : UInt8) : ∀ (k : Nat) (a X Y p : UInt8) (R : Ram),
    p &&& 4 ≠ 0 → (R 3).toNat = k + 1 → Y.toNat + k ≤ 0x24 → X.toNat + k ≤ 0xFE →
    ∃ a' p' R', p' &&& 4 ≠ 0 ∧
      nrun prg inW6 (6 * (k + 1)) ⟨0x8F47, a, X, Y, s, p⟩ R =
        some (⟨0x8F53, a', X + (k + 1).toUInt8, Y + (k + 1).toUInt8, s, p'⟩, R') ∧ R' 3 = 0 ∧
      ∀ b : UInt16, b ≠ 3 → (b.toNat < 772 + X.toNat ∨ 772 + X.toNat + (k + 1) ≤ b.toNat) → R' b = R b
  | 0, a, X, Y, p, R, hi, h3, hy, hx => by
    have e3 : R 3 = 1 := UInt8.toNat_inj.mp (by simpa using h3)
    obtain ⟨p', hi', hr⟩ := iterW prg hc a X Y s p R hi (UInt8.le_iff_toNat_le.mpr (by simp; omega))
      0x8F53 (by simp [e3])
    refine ⟨_, p', _, hi', by simpa using hr, by simp only [upd, ite_true]; rw [e3]; decide, fun b b3 hb => ?_⟩
    have hne : b ≠ 772 + X.toUInt16 := by
      intro e; rw [e, a16 _ _ (by decide)] at hb; simp at hb; omega
    simp [upd, b3, hne]
  | k + 1, a, X, Y, p, R, hi, h3, hy, hx => by
    have e3 : R 3 - 1 ≠ 0 := by
      intro e
      have : (R 3 - 1).toNat = 0 := by rw [e]; rfl
      simp [UInt8.toNat_sub] at this; omega
    obtain ⟨p1, hi1, hr1⟩ := iterW prg hc a X Y s p R hi (UInt8.le_iff_toNat_le.mpr (by simp; omega))
      0x8F47 (by rw [if_neg e3])
    generalize hR1 : upd (upd R (772 + X.toUInt16) (R (0x7D7 + Y.toUInt16))) 3 (R 3 - 1) = R1 at hr1
    have h31 : (R1 3).toNat = k + 1 := by
      rw [← hR1]; simp [upd]; omega
    have hx1 : (X + 1).toNat = X.toNat + 1 := u8_succ X (by omega)
    have hy1 : (Y + 1).toNat = Y.toNat + 1 := u8_succ Y (by omega)
    obtain ⟨a2, p2, R2, hi2, hr2, h32, hfr2⟩ := loopW prg hc s k _ (X + 1) (Y + 1) p1 R1 hi1 h31 (by omega) (by omega)
    refine ⟨a2, p2, R2, hi2, ?_, h32, fun b b3 hb => ?_⟩
    · rw [show 6 * (k + 1 + 1) = 6 + 6 * (k + 1) by omega]
      rw [nrun_trans hr1 hr2, toU8_succ, toU8_succ]
    · have hne : b ≠ 772 + X.toUInt16 := by
        intro e; rw [e, a16 _ _ (by decide)] at hb; simp at hb; omega
      rw [hfr2 b b3 (by rw [hx1]; omega), ← hR1]
      simp [upd, b3, hne]


/-! ## Stack and buffer addresses -/

/-- The cell `pha` writes at `S = s`. -/
def stkW (s : UInt8) : UInt16 := ((256 : UInt16) ||| s.toUInt16) &&& 2047
/-- The cells `pla`/`rts` read at `S = s`: one and two above. -/
def stkR (s : UInt8) (k : UInt16) : UInt16 := ((256 : UInt16) ||| (s.toUInt16 + k) % 256) &&& 2047

theorem stkW_nat (s : UInt8) : 256 ≤ (stkW s).toNat ∧ (stkW s).toNat < 512 := by
  have h1 : (256 : UInt16) ≤ stkW s := by unfold stkW; bv_decide
  have h2 : stkW s < 512 := by unfold stkW; bv_decide
  exact ⟨UInt16.le_iff_toNat_le.mp h1, UInt16.lt_iff_toNat_lt.mp h2⟩

theorem stkR_nat (s : UInt8) (k : UInt16) : 256 ≤ (stkR s k).toNat ∧ (stkR s k).toNat < 512 := by
  have h1 : (256 : UInt16) ≤ stkR s k := by unfold stkR; bv_decide
  have h2 : stkR s k < 512 := by unfold stkR; bv_decide
  exact ⟨UInt16.le_iff_toNat_le.mp h1, UInt16.lt_iff_toNat_lt.mp h2⟩

theorem stkR_ne_W (s : UInt8) : stkR s 1 ≠ stkW s ∧ stkR s 2 ≠ stkW s := by
  unfold stkR stkW; constructor <;> bv_decide

theorem stkR_pla (s : UInt8) : stkR (s + -1) 1 = stkW s := by unfold stkR stkW; bv_decide

theorem ne_of_nat {a b : UInt16} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-! ## `OutputNumbers` with a selector below 6 -/

set_option maxHeartbeats 2000000 in
/-- **`OutputNumbers` from `$8F11`, selector `n < 6`**, with the table entries `T1` (address low), `L` (digit
count) and `D` (digit offset end) for `n`, and the header byte `H`. From `S = s`, it returns through the `rts` to
`ret + 1` with `S = s + 2`. The offset `o = $0300` ends at `o + L + 3`; the record's header byte `H` is at
`$0301 + o`, the count `L` at `$0303 + o`, the terminator at `$0304 + o + L`; nothing else changes but `$02`,
`$03` and the `pha` cell. -/
theorem onW (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (n L D H T1 : UInt8) (hn : (a + 1) &&& 15 = n) (hn6 : n < 6)
    (hT1 : prg ((0x8EF4 : UInt16) + (n <<< (1 : UInt8)).toUInt16 &&& 32767) = T1)
    (hT2 : prg ((0x8EF5 : UInt16) + (n <<< (1 : UInt8)).toUInt16 &&& 32767) = L)
    (hD : prg (0x8F00 + n.toUInt16 &&& 32767) = D) (hH : H = if n = 0 then 0x22 else 0x20)
    (hL1 : 1 ≤ L.toNat) (hL6 : L.toNat ≤ 6) (hLD : L.toNat ≤ D.toNat) (hD24 : D.toNat ≤ 0x24)
    (ho : (R 0x300).toNat ≤ 0xE0)
    (lo hi8 : UInt8) (h1 : R (stkR s 1) = lo) (h2 : R (stkR s 2) = hi8)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8) (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) :
    ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧
      nrun prg inW6 N ⟨0x8F11, a, X, Y, s, p⟩ R =
        some (⟨(lo.toUInt16 ||| hi8.toUInt16 <<< 8) + 1, a', x', y', s + 2, p'⟩, R') ∧
      R' 0x300 = R 0x300 + L + 3 ∧ R' (0x301 + (R 0x300).toUInt16) = H ∧
      R' (0x303 + (R 0x300).toUInt16) = L ∧ R' (0x304 + (R 0x300 + L).toUInt16) = 0 ∧
      ∀ b : UInt16, b ≠ 2 → b ≠ 3 → b ≠ 0x300 → b ≠ stkW s →
        (b.toNat < 0x301 + (R 0x300).toNat ∨ 0x304 + (R 0x300).toNat + L.toNat < b.toNat) → R' b = R b := by
  generalize hoo : R 0x300 = o at ho ⊢
  have hoN := ho
  have hn' : n.toNat < 6 := UInt8.lt_iff_toNat_lt.mp hn6
  have hoL : (o + L).toNat = o.toNat + L.toNat := by simp [UInt8.toNat_add]; omega
  have hoL3 : (o + L + 3).toNat = o.toNat + L.toNat + 3 := by simp [UInt8.toNat_add]; omega
  have n769 : (769 + o.toUInt16 : UInt16).toNat = 769 + o.toNat := a16 _ _ (by decide)
  have n770 : (770 + o.toUInt16 : UInt16).toNat = 770 + o.toNat := a16 _ _ (by decide)
  have n771 : (771 + o.toUInt16 : UInt16).toNat = 771 + o.toNat := a16 _ _ (by decide)
  have n772 : (772 + (o + L).toUInt16 : UInt16).toNat = 772 + o.toNat + L.toNat := by
    rw [a16 _ _ (by decide), hoL]; simp; omega
  have sW := stkW_nat s
  have sR1 := stkR_nat s 1
  have sR2 := stkR_nat s 2
  -- prefix and selector check
  obtain ⟨p1, hi1, r1⟩ := bP11 prg hc a X Y s p R hi
  rw [hn] at r1
  obtain ⟨p2, hi2, r2⟩ := b0lo prg hc n X Y s p1 R hi1 hn6
  obtain ⟨p3, hi3, r3⟩ := b1 prg hc n X Y s p2 R hi2
  rw [hoo] at r3
  change _ = some (_, upd R (stkW s) n) at r3
  generalize hR1 : upd R (stkW s) n = R1 at r3
  -- the header byte
  have r4 : ∃ k p4, p4 &&& 4 ≠ 0 ∧
      nrun prg inW6 k ⟨0x8F22, 0x20, o, n <<< (1 : UInt8), s + -1, p3⟩ R1 =
        some (⟨0x8F28, H, o, n <<< (1 : UInt8), s + -1, p4⟩, R1) := by
    by_cases hz : n = 0
    · subst hz
      obtain ⟨p4, hi4, r⟩ := b2z prg hc 0x20 o (s + -1) p3 R1 hi3
      exact ⟨3, p4, hi4, by rw [hH]; simpa using r⟩
    · have hy : n <<< (1 : UInt8) ≠ 0 := by revert hz hn6; bv_decide
      obtain ⟨p4, hi4, r⟩ := b2nz prg hc 0x20 o _ (s + -1) p3 R1 hi3 hy
      exact ⟨2, p4, hi4, by rw [hH, if_neg hz]; exact r⟩
  obtain ⟨k4, p4, hi4, r4⟩ := r4
  obtain ⟨p5, hi5, r5⟩ := b3 prg hc H o (n <<< (1 : UInt8)) (s + -1) p4 R1 hi4
  rw [hT1, hT2] at r5
  generalize hR3 : upd (upd (upd R1 (769 + o.toUInt16) H) (770 + o.toUInt16) T1) (771 + o.toUInt16) L = R3 at r5
  have e3 : ∀ b : UInt16, b.toNat < 769 + o.toNat ∨ 771 + o.toNat < b.toNat → R3 b = R1 b := by
    intro b hb
    rw [← hR3]
    simp only [upd]
    rw [if_neg (ne_of_nat (by omega)), if_neg (ne_of_nat (by omega)), if_neg (ne_of_nat (by omega))]
  have hst : R3 ((256 ||| ((s + -1).toUInt16 + 1) % 256) &&& 2047) = n := by
    change R3 (stkR (s + -1) 1) = n
    rw [stkR_pla, e3 _ (by omega), ← hR1]; simp [upd]
  obtain ⟨p6, hi6, r6⟩ := b4 prg hc L o (n <<< (1 : UInt8)) (s + -1) p5 n R3 hi5 hst
  rw [hD, hT2, neg1_1] at r6
  generalize hR4 : upd (upd R3 3 L) 2 o = R4 at r6
  have h43 : (R4 3).toNat = L.toNat - 1 + 1 := by rw [← hR4]; simp [upd]; omega
  have hDL : (D - L).toNat = D.toNat - L.toNat := by
    rw [UInt8.toNat_sub_of_le]; exact UInt8.le_iff_toNat_le.mpr hLD
  obtain ⟨a7, p7, R5, hi7, r7, h53, hfr5⟩ :=
    loopW prg hc s (L.toNat - 1) (D - L) o (D - L) p6 R4 hi6 h43 (by omega) (by omega)
  have eL : (L.toNat - 1 + 1).toUInt8 = L := by
    rw [show L.toNat - 1 + 1 = L.toNat by omega]; exact UInt8.ofNat_toNat
  rw [eL] at r7
  obtain ⟨p8, hi8', r8⟩ := bT prg hc a7 (o + L) (D - L + L) s p7 R5 hi7
  generalize hR6 : upd (upd R5 (772 + (o + L).toUInt16) 0) 768 (o + L + 3) = R6 at r8
  have e6 : ∀ b : UInt16, b ≠ 2 → b ≠ 3 → b ≠ 768 →
      (b.toNat < 769 + o.toNat ∨ 772 + o.toNat + L.toNat < b.toNat) → R6 b = R1 b := by
    intro b b2 b3 b768 hb
    rw [← hR6]
    simp only [upd]
    rw [if_neg b768, if_neg (ne_of_nat (by omega)), hfr5 b b3 (by omega), ← hR4]
    simp only [upd]
    rw [if_neg b2, if_neg b3, e3 b (by omega)]
  have eR6 : ∀ b : UInt16, b ≠ 768 → b ≠ 772 + (o + L).toUInt16 → b.toNat < 772 + o.toNat → b ≠ 2 → b ≠ 3 →
      R6 b = R3 b := by
    intro b b768 bt hb b2 b3
    rw [← hR6]; simp only [upd]
    rw [if_neg b768, if_neg bt, hfr5 b b3 (by omega), ← hR4]
    simp only [upd]; rw [if_neg b2, if_neg b3]
  have h1' : R6 (stkR s 1) = lo := by
    rw [e6 _ (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (by omega),
      ← hR1]
    simp only [upd]; rw [if_neg (stkR_ne_W s).1]; exact h1
  have h2' : R6 (stkR s 2) = hi8 := by
    rw [e6 _ (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (by omega),
      ← hR1]
    simp only [upd]; rw [if_neg (stkR_ne_W s).2]; exact h2
  have r9 := bRts prg hc 0 (o + L + 3) (D - L + L) s p8 lo hi8 R6 hi8' h1' h2' hr1 hr2
  refine ⟨_, 0, o + L + 3, D - L + L, p8, R6, hi8',
    nrun_trans r1 (nrun_trans r2 (nrun_trans r3 (nrun_trans r4 (nrun_trans r5 (nrun_trans r6
      (nrun_trans r7 (nrun_trans r8 r9))))))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hR6]; simp [upd]
  · rw [eR6 _ (ne_of_nat (by rw [n769]; simp; omega)) (ne_of_nat (by rw [n769, n772]; omega))
      (by rw [n769]; omega) (ne_of_nat (by rw [n769]; simp; omega)) (ne_of_nat (by rw [n769]; simp; omega)), ← hR3]
    simp only [upd]
    rw [if_neg (ne_of_nat (by rw [n769, n771]; omega)), if_neg (ne_of_nat (by rw [n769, n770]; omega))]
    simp
  · rw [eR6 _ (ne_of_nat (by rw [n771]; simp; omega)) (ne_of_nat (by rw [n771, n772]; omega))
      (by rw [n771]; omega) (ne_of_nat (by rw [n771]; simp; omega)) (ne_of_nat (by rw [n771]; simp; omega)), ← hR3]
    simp only [upd]; simp
  · rw [← hR6]; simp only [upd]
    rw [if_neg (ne_of_nat (by rw [n772]; simp; omega))]; simp
  · intro b b2 b3 b768 bW hb
    rw [e6 b b2 b3 b768 (by omega), ← hR1]
    simp only [upd]; rw [if_neg bW]


/-! ## `OutputNumbers` for every selector -/

/-- Digit count of selector `n < 6` (`$8EF5 + 2n`): 6 (top score, score ×2), 2 (coins ×2), 3 (timer). -/
def w6Len (n : UInt8) : UInt8 := if n = 0 ∨ n = 1 ∨ n = 2 then 6 else if n = 5 then 3 else 2
/-- Header byte (PPU address high): `$22` for selector 0, else `$20`. -/
def w6Hdr (n : UInt8) : UInt8 := if n = 0 then 0x22 else 0x20

/-- What `OutputNumbers` does to RAM with selector `n` at `S = s`. Selector 6 or more: nothing. Below 6: the
record `w6Hdr n`, lo, `w6Len n`, digits at offset `o = R $0300`, a terminator after it, `$0300 := o + len + 3`;
besides these only `$02`, `$03` and the `pha` cell change. -/
def W6Out (n s : UInt8) (R R' : Ram) : Prop :=
  if n < 6 then
    R' 0x300 = R 0x300 + w6Len n + 3 ∧ R' (0x301 + (R 0x300).toUInt16) = w6Hdr n ∧
      R' (0x303 + (R 0x300).toUInt16) = w6Len n ∧ R' (0x304 + (R 0x300 + w6Len n).toUInt16) = 0 ∧
      ∀ b : UInt16, b ≠ 2 → b ≠ 3 → b ≠ 0x300 → b ≠ stkW s →
        (b.toNat < 0x301 + (R 0x300).toNat ∨ 0x304 + (R 0x300).toNat + (w6Len n).toNat < b.toNat) → R' b = R b
  else R' = R

set_option maxHeartbeats 2000000 in
/-- **`OutputNumbers` from `$8F11`, any selector**, returning through its `rts`. -/
theorem onRun (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (ho : (R 0x300).toNat ≤ 0xE0)
    (lo hi8 : UInt8) (h1 : R (stkR s 1) = lo) (h2 : R (stkR s 2) = hi8)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8) (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) :
    ∃ N a' x' y' p' R', p' &&& 4 ≠ 0 ∧
      nrun prg inW6 N ⟨0x8F11, a, X, Y, s, p⟩ R =
        some (⟨(lo.toUInt16 ||| hi8.toUInt16 <<< 8) + 1, a', x', y', s + 2, p'⟩, R') ∧
      W6Out ((a + 1) &&& 15) s R R' := by
  have hc' := hc
  generalize hn : (a + 1) &&& 15 = n
  by_cases hn6 : n < 6
  · simp only [W6Out, hn6, if_true]
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by revert hn6; bv_decide
    wc
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact onW prg hc' a X Y s p R hi 0 6 6 0x22 0xF0 hn hn6 (by simp [w8EF4]) (by simp [w8EF5]) (by simp [w8F00])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
    · exact onW prg hc' a X Y s p R hi 1 6 0x0C 0x20 0x62 hn hn6 (by simp [w8EF6]) (by simp [w8EF7]) (by simp [w8F01])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
    · exact onW prg hc' a X Y s p R hi 2 6 0x12 0x20 0x62 hn hn6 (by simp [w8EF8]) (by simp [w8EF9]) (by simp [w8F02])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
    · exact onW prg hc' a X Y s p R hi 3 2 0x18 0x20 0x6D hn hn6 (by simp [w8EFA]) (by simp [w8EFB]) (by simp [w8F03])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
    · exact onW prg hc' a X Y s p R hi 4 2 0x1E 0x20 0x6D hn hn6 (by simp [w8EFC]) (by simp [w8EFD]) (by simp [w8F04])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
    · exact onW prg hc' a X Y s p R hi 5 3 0x24 0x20 0x7A hn hn6 (by simp [w8EFE]) (by simp [w8EFF]) (by simp [w8F05])
        rfl (by decide) (by decide) (by decide) (by decide) ho lo hi8 h1 h2 hr1 hr2
  · simp only [W6Out, hn6, if_false]
    have h6 : 6 ≤ n := by revert hn6; bv_decide
    obtain ⟨p1, hi1, r1⟩ := bP11 prg hc a X Y s p R hi
    rw [hn] at r1
    obtain ⟨p2, hi2, r2⟩ := b0hi prg hc n X Y s p1 R hi1 h6
    have r3 := bRts prg hc n X Y s p2 lo hi8 R hi2 h1 h2 hr1 hr2
    exact ⟨_, _, _, _, _, R, hi2, nrun_trans r1 (nrun_trans r2 r3), rfl⟩


/-! ## The record keeps `Committed` -/

theorem recSize_small (c : UInt8) (h : c.toNat ≤ 0x3F) : Smb.Committed.recSize c = 3 + c.toNat := by
  have hc : c ≤ 0x3F := UInt8.le_iff_toNat_le.mpr (by simpa using h)
  have e1 : c &&& 0x40 = 0 := by revert hc; bv_decide
  have e2 : c &&& 0x3F = c := by revert hc; bv_decide
  unfold Smb.Committed.recSize; simp [e1, e2]

theorem w6Len_bd (n : UInt8) : 2 ≤ (w6Len n).toNat ∧ (w6Len n).toNat ≤ 6 := by
  unfold w6Len; split <;> (try split) <;> decide

theorem w6Hdr_ne (n : UInt8) : w6Hdr n ≠ 0 := by unfold w6Hdr; split <;> decide

theorem u8_u16 (o : UInt8) : o.toNat.toUInt16 = o.toUInt16 := by
  apply UInt16.toNat_inj.mp; simp

/-- **W6's record keeps both buffers committed**, given that the new offset is within `lim1 ≤ $3E`. -/
theorem committed_w6 {lim1 lim2 : Nat} {n s : UInt8} {R R' : Ram} (hx : Smb.Committed.Committed lim1 lim2 R)
    (hl1 : lim1 ≤ 0x3E) (hl2 : lim2 ≤ 0x400) (hw : W6Out n s R R') (hlim : (R' 0x300).toNat ≤ lim1) :
    Smb.Committed.Committed lim1 lim2 R' := by
  unfold W6Out at hw
  split at hw
  · obtain ⟨e300, eH, eL, eT, hfr⟩ := hw
    have ho : (R 0x300).toNat ≤ lim1 := hx.1.2
    generalize hoo : R 0x300 = o at ho e300 eH eL eT hfr
    have hLb := w6Len_bd n
    generalize hLL : w6Len n = L at hLb e300 eL eT hfr
    have hoL : (o + L).toNat = o.toNat + L.toNat := by simp [UInt8.toNat_add]; omega
    have hoff : (R' 0x300).toNat = o.toNat + L.toNat + 3 := by rw [e300]; simp [UInt8.toNat_add]; omega
    have a3 : (0x301 : UInt16) + o.toNat.toUInt16 + 2 = 0x303 + o.toUInt16 := by
      rw [u8_u16]; apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add]; omega
    have eL' : R' ((0x301 : UInt16) + o.toNat.toUInt16 + 2) = L := by rw [a3]; exact eL
    have hrs : Smb.Committed.recSize L = 3 + L.toNat := recSize_small L (by omega)
    refine Smb.Sim.Reader.committed_append1 (x := R) hx hl1 hl2 ?_ ?_ ?_ ?_ hlim ?_ ?_
    · rw [hoo, u8_u16, eH]; exact w6Hdr_ne n
    · rw [hoo, eL']
      have h6 : L ≤ 6 := UInt8.le_iff_toNat_le.mpr (by simpa using hLb.2)
      have h2 : 2 ≤ L := UInt8.le_iff_toNat_le.mpr (by simpa using hLb.1)
      clear hfr eT eL eH e300 eL' a3 hoff hrs hx hlim hoo
      revert h6 h2; bv_decide
    · rw [hoo, eL', hrs]
      have : (0x301 : UInt16) + (o.toNat + (3 + L.toNat)).toUInt16 = 0x304 + (o + L).toUInt16 := by
        apply UInt16.toNat_inj.mp; simp [UInt16.toNat_add, UInt8.toNat_add]; omega
      rw [this]; exact eT
    · rw [hoo, eL', hrs, hoff]; omega
    · intro j hj
      rw [hoo] at hj
      have hn : ((0x301 : UInt16) + j.toUInt16).toNat = 0x301 + j := by simp [UInt16.toNat_add]; omega
      have sW := stkW_nat s
      exact hfr _ (ne_of_nat (by rw [hn]; simp; omega)) (ne_of_nat (by rw [hn]; simp; omega))
        (ne_of_nat (by rw [hn]; simp; omega))
        (ne_of_nat (by rw [hn]; omega)) (by rw [hn]; omega)
    · intro b h1 h2
      have hb1 : 0x340 ≤ b.toNat := UInt16.le_iff_toNat_le.mp h1
      have sW := stkW_nat s
      have := hoff ▸ hlim
      exact hfr b (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega))
        (ne_of_nat (by omega)) (by omega)
  · rw [hw]; exact hx


/-! ## `PrintStatusBarNumbers` (`$8F06`): two calls -/

theorem stk_jsr (s : UInt8) : stkR (s + -2) 1 = stkW (s + -1) ∧ stkR (s + -2) 2 = stkW s ∧ stkW (s + -1) ≠ stkW s ∧
    stkR s 1 ≠ stkW (s + -2) ∧ stkR s 2 ≠ stkW (s + -2) ∧ stkR s 1 ≠ stkW (s + -1) ∧ stkR s 2 ≠ stkW (s + -1) ∧
    stkR s 1 ≠ stkW s ∧ stkR s 2 ≠ stkW s ∧ s + -2 + 2 = s := by
  unfold stkR stkW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The RAM after `sta $00` and the `jsr $8F11` at `$8F08`. -/
def pbRam (R : Ram) (a s : UInt8) : Ram := upd (upd (upd R 0 a) (stkW s) 0x8F) (stkW (s + -1)) 0x0A

set_option maxHeartbeats 2000000 in
/-- **`PrintStatusBarNumbers` from `$8F06`**: `OutputNumbers` for `a` (at `S - 2`, returning to `$8F0B`), then for
`a >>> 4`, returning through the second `rts` to `ret + 1` with `S = s + 2`. -/
theorem pbRun (prg : Ram) (hc : WC prg) (a X Y s p : UInt8) (R : Ram) (hi : p &&& 4 ≠ 0)
    (ho : (R 0x300).toNat ≤ 0xD0)
    (lo hi8 : UInt8) (h1 : R (stkR s 1) = lo) (h2 : R (stkR s 2) = hi8)
    (hr1 : (32768 : UInt16) ≤ lo.toUInt16 ||| hi8.toUInt16 <<< 8) (hr2 : lo.toUInt16 ||| hi8.toUInt16 <<< 8 ≤ (65519 : UInt16)) :
    ∃ N a' x' y' p' R1 R', p' &&& 4 ≠ 0 ∧
      nrun prg inW6 N ⟨0x8F06, a, X, Y, s, p⟩ R =
        some (⟨(lo.toUInt16 ||| hi8.toUInt16 <<< 8) + 1, a', x', y', s + 2, p'⟩, R') ∧
      W6Out ((a + 1) &&& 15) (s + -2) (pbRam R a s) R1 ∧
      W6Out ((a >>> 1 >>> 1 >>> 1 >>> 1 + 1) &&& 15) s R1 R' := by
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := stk_jsr s
  have sW := stkW_nat s
  have sW1 := stkW_nat (s + -1)
  have sW2 := stkW_nat (s + -2)
  have r1 := bP06 prg hc a X Y s p R hi
  change _ = some (_, pbRam R a s) at r1
  have q300 : pbRam R a s 0x300 = R 0x300 := by
    simp only [pbRam, upd]
    rw [if_neg (ne_of_nat (by simp; omega)), if_neg (ne_of_nat (by simp; omega)), if_neg (by decide)]
  have q1 : pbRam R a s (stkR (s + -2) 1) = 0x0A := by rw [j1]; simp [pbRam, upd]
  have q2 : pbRam R a s (stkR (s + -2) 2) = 0x8F := by rw [j2]; simp only [pbRam, upd]; rw [if_neg (Ne.symm j3)]; simp
  obtain ⟨N1, a1, x1, y1, p1, R1, hi1, r2, w1⟩ := onRun prg hc a X Y (s + -2) p (pbRam R a s) hi
    (by rw [q300]; omega) 0x0A 0x8F q1 q2 (by decide) (by decide)
  rw [show ((0x0A : UInt8).toUInt16 ||| (0x8F : UInt8).toUInt16 <<< 8) + 1 = 0x8F0B by decide, j10] at r2
  -- RAM facts after the first call
  have f1 : ∀ b : UInt16, b ≠ 2 → b ≠ 3 → b ≠ 0x300 → b ≠ stkW (s + -2) → b.toNat < 0x301 →
      R1 b = pbRam R a s b := by
    intro b b2 b3 b300 bW hb
    unfold W6Out at w1; split at w1
    · exact w1.2.2.2.2 b b2 b3 b300 bW (by omega)
    · rw [w1]
  have e0 : R1 0 = a := by
    rw [f1 0 (by decide) (by decide) (by decide) (ne_of_nat (by simp; omega)) (by decide)]; simp [pbRam, upd]
    rw [if_neg (ne_of_nat (by simp; omega)), if_neg (ne_of_nat (by simp; omega))]
  have e1 : R1 (stkR s 1) = lo := by
    have sR := stkR_nat s 1
    rw [f1 _ (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) j4 (by omega)]
    simp only [pbRam, upd]; rw [if_neg j6, if_neg j8, if_neg (ne_of_nat (by simp; omega))]; exact h1
  have e2 : R1 (stkR s 2) = hi8 := by
    have sR := stkR_nat s 2
    rw [f1 _ (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) (ne_of_nat (by simp; omega)) j5 (by omega)]
    simp only [pbRam, upd]; rw [if_neg j7, if_neg j9, if_neg (ne_of_nat (by simp; omega))]; exact h2
  have e300 : (R1 0x300).toNat ≤ 0xE0 := by
    unfold W6Out at w1; split at w1
    · rw [w1.1, q300]; have := w6Len_bd ((a + 1) &&& 15); simp [UInt8.toNat_add]; omega
    · rw [w1, q300]; omega
  obtain ⟨p2, hi2, r3⟩ := bMid prg hc a1 x1 y1 s p1 R1 hi1
  rw [e0] at r3
  obtain ⟨N3, a3, x3, y3, p3, R', hi3, r4, w2⟩ := onRun prg hc _ x1 y1 s p2 R1 hi2 e300 lo hi8 e1 e2 hr1 hr2
  exact ⟨_, a3, x3, y3, p3, R1, R', hi3, nrun_trans r1 (nrun_trans r2 (nrun_trans r3 r4)), w1, w2⟩

end Smb.Sim.Reader
