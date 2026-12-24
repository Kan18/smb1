import Smb.Routine.InitializeMemory

/-!
# `InitializeMemory` (`$90CC`): the exact cycle count

`InitializeMemory.initMem_call` leaves the cycle counter existential. Here the same segments are run again with the
counter explicit, so the call's cycle count is a closed term: `initMemCyc y` for `Y = y` on entry.
`initMemCyc 0x4B` (`InitializeArea`'s call) is **33,654** cycles (`initMemCyc_4B`). That is more than one NTSC frame
(29,780⅔ CPU cycles, 89,342 PPU dots): a frame ends while the clear runs, without an NMI, since generation is off.

Per-segment cycles (bus accesses of `Plain`, one per cycle):
* `imTestC` (`$90D4` → `$90DE`): 11 off page 1; on page 1, 9 for the skipped stack bytes (`Y ≥ $60`), 14 otherwise;
* `imDecC` (`$90DE` → loop or `$90E3`): 7 taken, 6 on the last byte;
* `imStxC` 3, `imTailC` 5 taken / 4 on the last page, `imHeadC` 7.
-/
namespace Smb.Routine.InitMemCycles
open Smb.Routine
set_option linter.unusedVariables false

/-- Cycles of `$90D4`–`$90DD` for page `x`, byte `y`. -/
def tCyc (x y : UInt8) : UInt64 := bif x == 1 then (bif 0x60 ≤ y then 9 else 14) else 11

/-- Cycles of `$90DE`–`$90E2`. -/
def dCyc (y : UInt8) : UInt64 := bif y == 0 then 6 else 7

/-- The byte loop on page `x` from byte `n` down to 0. -/
def bytesCyc (x : UInt8) : Nat → UInt64
  | 0 => tCyc x 0 + 6
  | n + 1 => tCyc x (UInt8.ofNat (n + 1)) + 7 + bytesCyc x n

/-- The page loop from page `n` down to 0, each page from `$FF`. -/
def pagesCyc : Nat → UInt64
  | 0 => 3 + bytesCyc 0 255 + 4
  | n + 1 => 3 + bytesCyc (UInt8.ofNat (n + 1)) 255 + 5 + pagesCyc n

/-- The whole call, `$90CC` to its `rts` at `$90E6` (not executed), entered with `Y = y`. -/
def initMemCyc (y : UInt8) : UInt64 := 7 + 3 + bytesCyc 7 y.toNat + 5 + pagesCyc 6

set_option maxHeartbeats 4000000 in
theorem imTestC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90D4 ≤ a && a ≤ 0x90DD) = true → a ≠ stop)
    (m : Nat) (x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false)
    (h6 : ram 6 = 0) (h7 : ram 7 = x) (hx : x ≤ 7) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0x90D4, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90DE, 0, x, y, sp, p'⟩, imClr1 x y ram, prg, cyc + tCyc x y, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0x90D4, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI, h6, h7] until 0x90DE
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [imClr1, tCyc]

set_option maxHeartbeats 4000000 in
theorem imDecC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90DE ≤ a && a ≤ 0x90E2) = true → a ≠ stop)
    (m : Nat) (x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x90DE, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨bif y == 0 then 0x90E3 else 0x90D4, 0, x, y - 1, sp, p'⟩, ram, prg,
        cyc + dCyc y, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x90DE, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until [0x90E3, 0x90D4]
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [dCyc]

set_option maxHeartbeats 4000000 in
theorem imStxC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90D2 ≤ a && a ≤ 0x90D3) = true → a ≠ stop)
    (m : Nat) (x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 1)).run ⟨⟨0x90D2, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90D4, 0, x, y, sp, p'⟩, imStx x ram, prg, cyc + 3, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 1)).run ⟨⟨0x90D2, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0x90D4
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [imStx]

set_option maxHeartbeats 4000000 in
theorem imTailC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90E3 ≤ a && a ≤ 0x90E5) = true → a ≠ stop)
    (m : Nat) (x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false) (hx : x ≤ 7) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0x90E3, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨bif x == 0 then 0x90E6 else 0x90D2, 0, x - 1, y, sp, p'⟩, ram, prg,
        cyc + (bif x == 0 then 4 else 5), bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0x90E3, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until [0x90E6, 0x90D2]
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

set_option maxHeartbeats 4000000 in
theorem imHeadC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90CC ≤ a && a ≤ 0x90D1) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x90CC, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90D2, 0, 7, y, sp, p'⟩, imSta6 ram, prg, cyc + 7, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, initMemCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x90CC, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0x90D2
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [imSta6]

theorem dCyc_ne {y : UInt8} (h : y ≠ 0) : dCyc y = 7 := by
  have : (y == 0) = false := by simpa using h
  simp [dCyc, this]

/-- The byte loop, by induction on `y`, cycles explicit. -/
theorem imBytesC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90D4 ≤ a && a ≤ 0x90E2) = true → a ≠ stop)
    (x sp : UInt8) (prg : UInt16 → UInt8) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hx : x ≤ 7) (n : Nat) :
    ∀ (m : Nat) (y p : UInt8) (ram : UInt16 → UInt8) (cyc : UInt64), y.toNat = n →
    (p &&& 4 == 0) = false → ram 6 = 0 → ram 7 = x →
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 8 * (n + 1))).run ⟨⟨0x90D4, 0, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90E3, 0, x, 0xFF, sp, p'⟩, imClrBytes x y ram, prg, cyc + bytesCyc x n, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hsT : ∀ a : UInt16, (0x90D4 ≤ a && a ≤ 0x90DD) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsD : ∀ a : UInt16, (0x90DE ≤ a && a ≤ 0x90E2) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  induction n with
  | zero =>
    intro m y p ram cyc hy hI h6 h7
    have hy0 : y = 0 := by
      apply UInt8.toNat_inj.mp; simpa using hy
    subst hy0
    obtain ⟨j1, p1, h1, hI1⟩ := imTestC stop hsT (m + 3) x 0 sp p ram prg cyc bad hcode hI h6 h7 hx
    obtain ⟨j2, p2, h2, hI2⟩ := imDecC stop hsD (j1 + m) x 0 sp p1 (imClr1 x 0 ram) prg (cyc + tCyc x 0) bad hcode hI1
    refine ⟨j2 + j1, p2, ?_, hI2⟩
    have e1 : m + 8 * (0 + 1) = m + 3 + 5 := by omega
    have e2 : j1 + (m + 3) = j1 + m + 3 := by omega
    have e3 : j2 + j1 + m = j2 + (j1 + m) := by omega
    have ec : cyc + tCyc x 0 + dCyc 0 = cyc + bytesCyc x 0 := by
      simp only [bytesCyc, dCyc]; rw [UInt64.add_assoc]; rfl
    rw [e1, h1, e2, h2, e3, imClr1_bytes_zero, ec]
    rfl
  | succ n ih =>
    intro m y p ram cyc hy hI h6 h7
    obtain ⟨hn, hy0⟩ := toNat_pred y n hy
    obtain ⟨j1, p1, h1, hI1⟩ := imTestC stop hsT (m + 8 * (n + 1) + 3) x y sp p ram prg cyc bad hcode hI h6 h7 hx
    obtain ⟨j2, p2, h2, hI2⟩ := imDecC stop hsD (j1 + m + 8 * (n + 1)) x y sp p1 (imClr1 x y ram) prg
      (cyc + tCyc x y) bad hcode hI1
    obtain ⟨j3, p3, h3, hI3⟩ := ih (j2 + (j1 + m)) (y - 1) p2 (imClr1 x y ram) (cyc + tCyc x y + dCyc y) hn hI2
      (imClr1_6 x y ram h6) (imClr1_7 x y ram h7)
    refine ⟨j3 + (j2 + j1), p3, ?_, hI3⟩
    have hb : (y == 0) = false := by simpa using hy0
    have e1 : m + 8 * (n + 1 + 1) = m + 8 * (n + 1) + 3 + 5 := by omega
    have e2 : j1 + (m + 8 * (n + 1) + 3) = j1 + m + 8 * (n + 1) + 3 := by omega
    have e3 : j2 + (j1 + m + 8 * (n + 1)) = j2 + (j1 + m) + 8 * (n + 1) := by omega
    have e4 : j3 + (j2 + j1) + m = j3 + (j2 + (j1 + m)) := by omega
    have hyv : UInt8.ofNat (n + 1) = y := by rw [← hy, UInt8.ofNat_toNat]
    have ec : cyc + tCyc x y + dCyc y + bytesCyc x n = cyc + bytesCyc x (n + 1) := by
      simp only [bytesCyc, hyv, dCyc_ne hy0, UInt64.add_assoc]
    rw [e1, h1, e2, h2, hb, Bool.cond_false, e3, h3, e4, imClrBytes_succ x y hy0, ec]

theorem tail_ne {x : UInt8} (h : x ≠ 0) : (bif x == 0 then (4 : UInt64) else 5) = 5 := by
  have : (x == 0) = false := by simpa using h
  simp [this]

/-- The page loop with `Y = $FF`, by induction on `x`, cycles explicit. -/
theorem imPagesC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90D2 ≤ a && a ≤ 0x90E5) = true → a ≠ stop)
    (sp : UInt8) (prg : UInt16 → UInt8) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (n : Nat) :
    ∀ (m : Nat) (x p : UInt8) (ram : UInt16 → UInt8) (cyc : UInt64), x.toNat = n → x ≤ 7 →
    (p &&& 4 == 0) = false → ram 6 = 0 →
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 2051 * (n + 1))).run ⟨⟨0x90D2, 0, x, 0xFF, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90E6, 0, 0xFF, 0xFF, sp, p'⟩, imClrPages x ram, prg, cyc + pagesCyc n, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hsS : ∀ a : UInt16, (0x90D2 ≤ a && a ≤ 0x90D3) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsB : ∀ a : UInt16, (0x90D4 ≤ a && a ≤ 0x90E2) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsT : ∀ a : UInt16, (0x90E3 ≤ a && a ≤ 0x90E5) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hyF : (0xFF : UInt8).toNat = 255 := by decide
  induction n with
  | zero =>
    intro m x p ram cyc hn hx hI h6
    have hx0 : x = 0 := by
      apply UInt8.toNat_inj.mp; simpa using hn
    subst hx0
    obtain ⟨j1, p1, h1, hI1⟩ := imStxC stop hsS (m + 2 + 8 * (255 + 1)) 0 0xFF sp p ram prg cyc bad hcode hI
    obtain ⟨j2, p2, h2, hI2⟩ := imBytesC stop hsB 0 sp prg bad hcode (by decide) 255 (j1 + m + 2) 0xFF p1 (imStx 0 ram)
      (cyc + 3) hyF hI1 (imStx_6 0 ram h6) (imStx_7 0 ram)
    obtain ⟨j3, p3, h3, hI3⟩ := imTailC stop hsT (j2 + (j1 + m)) 0 0xFF sp p2 (imClrBytes 0 0xFF (imStx 0 ram)) prg
      (cyc + 3 + bytesCyc 0 255) bad hcode hI2 (by decide)
    refine ⟨j3 + (j2 + j1), p3, ?_, hI3⟩
    have e1 : m + 2051 * (0 + 1) = m + 2 + 8 * (255 + 1) + 1 := by omega
    have e2 : j1 + (m + 2 + 8 * (255 + 1)) = j1 + m + 2 + 8 * (255 + 1) := by simp only [Nat.add_assoc]
    have e3 : j2 + (j1 + m + 2) = j2 + (j1 + m) + 2 := by omega
    have e4 : j3 + (j2 + j1) + m = j3 + (j2 + (j1 + m)) := by omega
    have ec : cyc + 3 + bytesCyc 0 255 + (bif (0 : UInt8) == 0 then (4 : UInt64) else 5) = cyc + pagesCyc 0 := by
      simp only [pagesCyc, UInt64.add_assoc]; rfl
    rw [e1, h1, e2, h2, e3, h3, e4, imClrPages_zero, ec]
    rfl
  | succ n ih =>
    intro m x p ram cyc hn hx hI h6
    obtain ⟨hn', hx0⟩ := toNat_pred x n hn
    have hx' : x - 1 ≤ 7 := by revert hx hx0; bv_decide (config := { enums := false })
    obtain ⟨j1, p1, h1, hI1⟩ := imStxC stop hsS (m + 2051 * (n + 1) + 2 + 8 * (255 + 1)) x 0xFF sp p ram prg cyc bad hcode hI
    obtain ⟨j2, p2, h2, hI2⟩ := imBytesC stop hsB x sp prg bad hcode hx 255 (j1 + m + 2051 * (n + 1) + 2) 0xFF p1
      (imStx x ram) (cyc + 3) hyF hI1 (imStx_6 x ram h6) (imStx_7 x ram)
    obtain ⟨j3, p3, h3, hI3⟩ := imTailC stop hsT (j2 + (j1 + m + 2051 * (n + 1))) x 0xFF sp p2
      (imClrBytes x 0xFF (imStx x ram)) prg (cyc + 3 + bytesCyc x 255) bad hcode hI2 hx
    rw [tail_ne hx0] at h3
    obtain ⟨j4, p4, h4, hI4⟩ := ih (j3 + (j2 + (j1 + m))) (x - 1) p3 (imClrBytes x 0xFF (imStx x ram))
      (cyc + 3 + bytesCyc x 255 + 5) hn' hx' hI3
      (imClrBytes_6 x 0xFF _ (imStx_6 x ram h6))
    refine ⟨j4 + (j3 + (j2 + j1)), p4, ?_, hI4⟩
    have hb : (x == 0) = false := by simpa using hx0
    have e1 : m + 2051 * (n + 1 + 1) = m + 2051 * (n + 1) + 2 + 8 * (255 + 1) + 1 := by omega
    have e2 : j1 + (m + 2051 * (n + 1) + 2 + 8 * (255 + 1)) = j1 + m + 2051 * (n + 1) + 2 + 8 * (255 + 1) := by
      simp only [Nat.add_assoc]
    have e3 : j2 + (j1 + m + 2051 * (n + 1) + 2) = j2 + (j1 + m + 2051 * (n + 1)) + 2 := by simp only [Nat.add_assoc]
    have e4 : j3 + (j2 + (j1 + m + 2051 * (n + 1))) = j3 + (j2 + (j1 + m)) + 2051 * (n + 1) := by
      simp only [Nat.add_assoc]
    have e5 : j4 + (j3 + (j2 + j1)) + m = j4 + (j3 + (j2 + (j1 + m))) := by omega
    have hxv : UInt8.ofNat (n + 1) = x := by rw [← hn, UInt8.ofNat_toNat]
    have ec : cyc + 3 + bytesCyc x 255 + 5 + pagesCyc n =
        cyc + pagesCyc (n + 1) := by
      simp only [pagesCyc, hxv, UInt64.add_assoc]
    rw [e1, h1, e2, h2, e3, h3, hb, Bool.cond_false, e4, h4, e5, imClrPages_succ x hx hx0, ec]

/-- **`InitializeMemory`, cycles explicit.** From `$90CC` to its `rts` at `$90E6`: `initMemRam`, in `initMemCyc y`
cycles. -/
theorem initMem_callC (stop : UInt16) (hstop : ∀ a : UInt16, (0x90CC ≤ a && a ≤ 0x90E5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x10CC initMemCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j p', ((CPU.runTo (σ := Plain) stop (m + 16411)).run ⟨⟨0x90CC, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x90E6, 0, 0xFF, 0xFF, sp, p'⟩, initMemRam y ram, prg, cyc + initMemCyc y, bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hsH : ∀ a : UInt16, (0x90CC ≤ a && a ≤ 0x90D1) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsS : ∀ a : UInt16, (0x90D2 ≤ a && a ≤ 0x90D3) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsB : ∀ a : UInt16, (0x90D4 ≤ a && a ≤ 0x90E2) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsT : ∀ a : UInt16, (0x90E3 ≤ a && a ≤ 0x90E5) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  have hsP : ∀ a : UInt16, (0x90D2 ≤ a && a ≤ 0x90E5) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide (config := { enums := false })
  let R1 := imSta6 ram
  let R2 := imStx 7 R1
  have h61 : R1 6 = 0 := by
    simp only [R1, imSta6]; bv_decide (config := { enums := false })
  obtain ⟨j0, p0, h0, hI0⟩ := imHeadC stop hsH (m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1)) + 1) a x y sp p ram prg cyc bad hcode hI
  obtain ⟨j1, p1, h1, hI1⟩ := imStxC stop hsS (j0 + (m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1)))) 7 y sp p0 R1 prg (cyc + 7) bad hcode hI0
  obtain ⟨j2, p2, h2, hI2⟩ := imBytesC stop hsB 7 sp prg bad hcode (by decide) y.toNat (j1 + (j0 + (m + 2051 * (6 + 1) + 2)) + (2048 - 8 * (y.toNat + 1))) y p1 R2 (cyc + 7 + 3) rfl hI1
    (imStx_6 7 R1 h61) (imStx_7 7 R1)
  obtain ⟨j3, p3, h3, hI3⟩ := imTailC stop hsT (j2 + (j1 + (j0 + (m + 2051 * (6 + 1)))) + (2048 - 8 * (y.toNat + 1))) 7 0xFF sp p2 (imClrBytes 7 y R2) prg (cyc + 7 + 3 + bytesCyc 7 y.toNat) bad hcode hI2 (by decide)
  rw [tail_ne (by decide : (7 : UInt8) ≠ 0)] at h3
  have h64 : imClrBytes 7 y R2 6 = 0 := imClrBytes_6 7 y _ (imStx_6 7 R1 h61)
  obtain ⟨j4, p4, h4, hI4⟩ := imPagesC stop hsP sp prg bad hcode 6 (j3 + (j2 + (j1 + (j0 + m))) + (2048 - 8 * (y.toNat + 1))) 6 p3 (imClrBytes 7 y R2) (cyc + 7 + 3 + bytesCyc 7 y.toNat + 5) (by decide) (by decide) hI3 h64
  have hyb : y.toNat ≤ 255 := by
    have := y.toNat_lt; omega
  refine ⟨j4 + (j3 + (j2 + (j1 + j0))) + (2048 - 8 * (y.toNat + 1)), p4, ?_, hI4⟩
  have e0 : m + 16411 = m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1)) + 1 + 3 := by omega
  have e1 : j0 + (m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1)) + 1) =
      j0 + (m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1))) + 1 := by omega
  have e2 : j1 + (j0 + (m + 2051 * (6 + 1) + 2 + 8 * (y.toNat + 1) + (2048 - 8 * (y.toNat + 1)))) =
      j1 + (j0 + (m + 2051 * (6 + 1) + 2)) + (2048 - 8 * (y.toNat + 1)) + 8 * (y.toNat + 1) := by omega
  have e3 : j2 + (j1 + (j0 + (m + 2051 * (6 + 1) + 2)) + (2048 - 8 * (y.toNat + 1))) =
      j2 + (j1 + (j0 + (m + 2051 * (6 + 1)))) + (2048 - 8 * (y.toNat + 1)) + 2 := by omega
  have e4 : j3 + (j2 + (j1 + (j0 + (m + 2051 * (6 + 1)))) + (2048 - 8 * (y.toNat + 1))) =
      j3 + (j2 + (j1 + (j0 + m))) + (2048 - 8 * (y.toNat + 1)) + 2051 * (6 + 1) := by omega
  have e5 : j4 + (j3 + (j2 + (j1 + j0))) + (2048 - 8 * (y.toNat + 1)) + m =
      j4 + (j3 + (j2 + (j1 + (j0 + m))) + (2048 - 8 * (y.toNat + 1))) := by omega
  have hc : ((7 : UInt8) == 0) = false := by decide
  rw [e0, h0, e1, h1, e2, h2, e3, h3, hc, Bool.cond_false]
  have hs : (7 : UInt8) - 1 = 6 := by decide
  have ec : cyc + 7 + 3 + bytesCyc 7 y.toNat + 5 + pagesCyc 6 =
      cyc + initMemCyc y := by
    simp only [initMemCyc, UInt64.add_assoc]
  rw [hs, e4, h4, e5, ec]
  have hr : imClrPages 6 (imClrBytes 7 y R2) = initMemRam y ram := initMemRam_compose y ram
  rw [hr]

set_option maxRecDepth 100000 in
/-- `InitializeArea`'s call (`Y = $4B`): 33,654 cycles. -/
theorem initMemCyc_4B : initMemCyc 0x4B = 33654 := by decide

/-- More than a frame: 29,781 CPU cycles is above the 89,342 / 3 a frame lasts. -/
theorem initMemCyc_4B_frame : 89342 < 3 * (initMemCyc 0x4B).toNat := by rw [initMemCyc_4B]; decide

#print axioms imBytesC
#print axioms imPagesC
#print axioms initMem_callC
#print axioms initMemCyc_4B
#print axioms initMemCyc_4B_frame

end Smb.Routine.InitMemCycles
