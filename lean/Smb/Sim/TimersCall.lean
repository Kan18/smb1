import Smb.Data.ProofRom
import Smb.Sim.PauseSeg
import Smb.Model.Play.Timers

/-!
# The handler's timers (`$80F0`→`$8138`, `S = $FC`): the `Plain` run

The timer loop (`$810E`, up to 36 passes) is an induction over two executed pieces, `tTest` (`$810E`→`$8116`) and
`tDex` (`$8116`→`$810E`/`$8119`), as in `Smb.Routine.InitializeMemory`; `tLoop_call` is the whole loop as a call
theorem with a fixed fuel, which `sym_run … calls` uses inside `timers_call` (the segment in `Plain`). The staged
segment is in `Smb.Sim.TimersSeg`.
-/
namespace Smb.Sim
open Smb.Abs Smb.Mach Smb.Plan Smb.Slice Smb.Hardware Smb.Routine Smb.Model.Play
set_option linter.unusedVariables false

def timersCode : List UInt8 := smbPrg% 0x80F0 72

set_option maxHeartbeats 4000000 in
/-- `$810E`: load the timer, and decrement it unless 0. -/
theorem tTest (stop : UInt16) (hstop : ∀ a : UInt16, (0x810E ≤ a && a ≤ 0x8115) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x00F0 timersCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' p' c', ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x810E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x8116, a', x, y, sp, p'⟩, tDec1 x ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, timersCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 3)).run ⟨⟨0x810E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until 0x8116
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [tDec1]

set_option maxHeartbeats 4000000 in
/-- `$8116`: `dex`, `bpl`. -/
theorem tDex (stop : UInt16) (hstop : ∀ a : UInt16, (0x8116 ≤ a && a ≤ 0x8118) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x00F0 timersCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j p' c', ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0x8116, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨bif (x - 1) &&& 0x80 == 0 then 0x810E else 0x8119, a, x - 1, y, sp, p'⟩, ram,
        prg, c', bad⟩).2 ∧ (p' &&& 4 == 0) = false := by
  simp only [CodeAt, timersCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0x8116, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hcode, hI] until [0x810E, 0x8119]
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

theorem tDec1_zero (ram : UInt16 → UInt8) : tDec1 0 ram = tDecN 0 ram := by
  funext i
  have e1 : tDec1 0 ram i = bif i == 0x780 && ram 0x780 != 0 then ram 0x780 - 1 else ram i := rfl
  have e2 : tDecN 0 ram i = bif 0x780 ≤ i && i ≤ 0x780 && ram i != 0 then ram i - 1 else ram i := rfl
  rw [e1, e2]
  by_cases hi : i = 0x780
  · subst hi; simp
  · have e : (i == 0x780) = false := by simpa using hi
    have e' : (0x780 ≤ i && i ≤ 0x780) = false := by revert hi; bv_decide
    simp only [e, e', Bool.false_and, Bool.cond_false]

theorem tDecN_succ (x : UInt8) (h0 : x ≠ 0) (hx : x ≤ 0x23) (ram : UInt16 → UInt8) :
    tDecN (x - 1) (tDec1 x ram) = tDecN x ram := by
  funext i
  have hm : (0x780 + x.toUInt16 &&& 0x7FF) = 0x780 + x.toUInt16 := by revert hx; bv_decide
  by_cases hi : i = 0x780 + x.toUInt16
  · subst hi
    simp only [tDec1, tDecN, hm, beq_self_eq_true, Bool.true_and, bne]
    generalize ram (0x780 + x.toUInt16) = r
    revert h0 hx
    bv_decide
  · have e : (i == 0x780 + x.toUInt16) = false := by simpa using hi
    simp only [tDec1, tDecN, hm, e, Bool.false_and, Bool.cond_false, bne]
    generalize ram i = r
    revert hi h0 hx
    bv_decide

/-- The timer loop from `X = x` (`x.toNat = n`), by induction on `n`. -/
theorem tLoop (stop : UInt16) (hstop : ∀ a : UInt16, (0x810E ≤ a && a ≤ 0x8118) = true → a ≠ stop)
    (y sp : UInt8) (prg : UInt16 → UInt8) (bad : Bool) (hcode : CodeAt prg 0x00F0 timersCode) (n : Nat) :
    ∀ (m : Nat) (a x p : UInt8) (ram : UInt16 → UInt8) (cyc : UInt64), x.toNat = n → n ≤ 0x23 →
    (p &&& 4 == 0) = false →
    ∃ j a' p' c', ((CPU.runTo (σ := Plain) stop (m + 5 * (n + 1))).run ⟨⟨0x810E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x8119, a', 0xFF, y, sp, p'⟩, tDecN x ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hsT : ∀ a : UInt16, (0x810E ≤ a && a ≤ 0x8115) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide
  have hsD : ∀ a : UInt16, (0x8116 ≤ a && a ≤ 0x8118) = true → a ≠ stop := by
    intro a h; apply hstop; revert h; bv_decide
  induction n with
  | zero =>
    intro m a x p ram cyc hx _ hI
    have hx0 : x = 0 := by apply UInt8.toNat_inj.mp; simpa using hx
    subst hx0
    obtain ⟨j1, a1, p1, c1, h1, hI1⟩ := tTest stop hsT (m + 2) a 0 y sp p ram prg cyc bad hcode hI
    obtain ⟨j2, p2, c2, h2, hI2⟩ := tDex stop hsD (j1 + m) a1 0 y sp p1 (tDec1 0 ram) prg c1 bad hcode hI1
    refine ⟨j2 + j1, a1, p2, c2, ?_, hI2⟩
    have e1 : m + 5 * (0 + 1) = m + 2 + 3 := by omega
    have e2 : j1 + (m + 2) = j1 + m + 2 := by omega
    have e3 : j2 + j1 + m = j2 + (j1 + m) := by omega
    rw [e1, h1, e2, h2, e3, tDec1_zero]
    rfl
  | succ n ih =>
    intro m a x p ram cyc hx hn hI
    obtain ⟨hn', hx0⟩ := toNat_pred x n hx
    have hx23 : x ≤ 0x23 := UInt8.le_iff_toNat_le.mpr (by rw [hx]; simpa using hn)
    obtain ⟨j1, a1, p1, c1, h1, hI1⟩ := tTest stop hsT (m + 5 * (n + 1) + 2) a x y sp p ram prg cyc bad hcode hI
    obtain ⟨j2, p2, c2, h2, hI2⟩ := tDex stop hsD (j1 + m + 5 * (n + 1)) a1 x y sp p1 (tDec1 x ram) prg c1 bad
      hcode hI1
    obtain ⟨j3, a3, p3, c3, h3, hI3⟩ := ih (j2 + (j1 + m)) a1 (x - 1) p2 (tDec1 x ram) c2 hn' (by omega) hI2
    refine ⟨j3 + (j2 + j1), a3, p3, c3, ?_, hI3⟩
    have hb : ((x - 1) &&& 0x80 == 0) = true := by revert hx0 hx23; bv_decide
    have e1 : m + 5 * (n + 1 + 1) = m + 5 * (n + 1) + 2 + 3 := by omega
    have e2 : j1 + (m + 5 * (n + 1) + 2) = j1 + m + 5 * (n + 1) + 2 := by omega
    have e3 : j2 + (j1 + m + 5 * (n + 1)) = j2 + (j1 + m) + 5 * (n + 1) := by omega
    have e4 : j3 + (j2 + j1) + m = j3 + (j2 + (j1 + m)) := by omega
    rw [e1, h1, e2, h2, hb, Bool.cond_true, e3, h3, e4, tDecN_succ x hx0 hx23]

/-- The timer loop as a call theorem (fuel `m + 180` for any `x ≤ $23`). -/
theorem tLoop_call (stop : UInt16) (hstop : ∀ a : UInt16, (0x810E ≤ a && a ≤ 0x8118) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hcode : CodeAt prg 0x00F0 timersCode) (hI : (p &&& 4 == 0) = false) (hx : x ≤ 0x23) :
    ∃ j a' p' c', ((CPU.runTo (σ := Plain) stop (m + 180)).run ⟨⟨0x810E, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x8119, a', 0xFF, y, sp, p'⟩, tDecN x ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hn : x.toNat ≤ 0x23 := UInt8.le_iff_toNat_le.mp hx
  obtain ⟨j, a', p', c', h, hI'⟩ := tLoop stop hstop y sp prg bad hcode x.toNat (m + 5 * (0x23 - x.toNat)) a x p ram
    cyc rfl hn hI
  refine ⟨j + 5 * (0x23 - x.toNat), a', p', c', ?_, hI'⟩
  have e1 : m + 180 = m + 5 * (0x23 - x.toNat) + 5 * (x.toNat + 1) := by omega
  have e2 : j + 5 * (0x23 - x.toNat) + m = j + (m + 5 * (0x23 - x.toNat)) := by omega
  rw [e1, h, e2]

theorem tDecN_frame (x : UInt8) (r : UInt16 → UInt8) (i : UInt16) (h : (0x780 ≤ i && i ≤ 0x7A3) = false)
    (hx : x ≤ 0x23) : tDecN x r i = r i := by
  simp only [tDecN]
  have : (0x780 ≤ i && i ≤ 0x780 + x.toUInt16) = false := by revert h hx; bv_decide
  simp only [this, Bool.false_and, Bool.cond_false]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem timers_call (stop : UInt16) (hstop : ∀ a : UInt16, (0x80F0 ≤ a && a ≤ 0x8137) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hc : CodeAt prg 0x00F0 timersCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 250)).run ⟨⟨0x80F0, a, x, y, 0xFC, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0x8138, a', x', y', 0xFC, p'⟩, timersApply ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  have hc' := hc
  simp only [CodeAt, timersCode, UInt16.reduceAdd] at hc'
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 250)).run ⟨⟨0x80F0, a, x, y, 0xFC, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hc', hI, hc, tDecN_frame] until 0x8138 calls [tLoop_call]
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish [timersApply, tDecN, tCtrl, tTop, rotApply, inc09]

end Smb.Sim
