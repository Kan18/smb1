import Smb.Data.ProofRom
import Smb.Routine.Common

/-!
# The flag sequence after the grab: the branches that set its length

Plain machine, as in `TimerStep` and `FlagRoutines`: each theorem runs the routine's bytes from its
entry, with RAM, registers and the rest of PRG arbitrary, to the end of the branch, and says which end
it reaches and what it wrote. They say nothing about whether or when the routine is called; the
frame-level bookkeeping is in `FlagPostCompose`.

* `FlagpoleRoutine` (`$B855`), `flagpole_reach`: the slide ends (`GiveFPScr`, `$B899`, which sets the
  engine to 5) only when the flag's `Y` (`$D4`) is at least `$AA` or Mario's (`$CE`) at least `$A2`.
  Otherwise, sliding (engine 4, climbing, flag in slot 5), the flag moves down by `1 + (dummy ≠ 0)`,
  at most 2 per update. The flag starts at `$30` (`FlagpoleObject`), so a high grab slides at least
  61 updates (`slide_steps`).
* `PlayerEndLevel`'s `ChkStop` (`$B2E3`), `chkStop_reach`: `StarFlagTaskControl` (`$0746`) goes from
  0 to 1, starting the tally, only when bit 0 of `Player_CollisionBits` (`$0490`) is clear: the
  castle walk's end. It never changes otherwise here.
* `RunStarFlagObj` (`$D2D9`), `starFlag_reach`: with the task at 5 or more it does nothing; else it
  dispatches through `JumpEngine` with the task in `A`.
* `GameTimerFireworks` (`$D2F2`), `fireworks_reach`: task 1 → 2 at once.
* `AwardGameTimerPoints` (`$D312`), `award_reach`: task 2 → 3 only when the three clock digits are all
  0; otherwise it calls `DigitsMathRoutine` with `Y = $23` and the last modifier `$FF` (−1).
* `DigitsMathRoutine`'s loop body (`$8F68`), `digitIter_reach`: one digit of the BCD add with borrow
  and carry into the previous modifier. `tally_model` iterates it: from modifiers `0,…,0,$FF`, any
  nonzero clock of BCD digits goes down by exactly one per call (`decide` over all 1,000 clocks).
* `RaiseFlagSetoffFWorks` (`$D34E`), `raise_reach`: while the star flag's `Y` is at least `$72` it is
  raised one pixel and the task kept; the star flag starts at `$90` (castle object), so task 3 lasts
  at least 32 updates (`raise_steps`).
* `DrawFlagSetTimer` / `DelayToAreaEnd` (`$D396`/`$D3A2`, after `DrawStarFlag` returns),
  `setTimer_reach` and `delay_reach`: task 3 → 4 sets `EnemyIntervalTimer` of the slot to 6; task
  4 → 5 only once that timer is 0 (and the event music buffer empty). Interval timers decrement only
  when `IntervalTimerControl` wraps (`TimerStep`), which gives `exitTicks`' `5 * 21 + 1`.

Together with `FlagRoutines.rdy_reach` (`LevelNumber` changes only at task 5) these are the ROM
branches behind `FlagExit.post` and `exitTicks`.
-/

namespace Smb.Routine.FlagPost
open Smb Smb.Routine

set_option linter.unusedVariables false

/-! ## `FlagpoleRoutine` -/

/-- `$B855`–`$B898`, up to `GiveFPScr`. -/
def flagpoleCode : List UInt8 :=
  smbPrg% 0xB855 68

/-- The slide is running: flag in slot 5 (`$1B` = `$30`), engine 4, Mario climbing. -/
def sliding (ram : UInt16 → UInt8) : Bool := ram 0x1B == 0x30 && ram 0x0E == 4 && ram 0x1D == 3

/-- The slide's end test. -/
def slideDone (ram : UInt16 → UInt8) : Bool := 0xAA ≤ ram 0xD4 || 0xA2 ≤ ram 0xCE

/-- Exits: `ExitFlagP` (`$B8B5`) without the flag; `GiveFPScr` (`$B899`, on to `AddToScore` and
engine 5) exactly when sliding and done; else `FPGfx` (`$B8AC`). The engine byte is not written on any
of them, and the flag's `Y` moves only while sliding and not done, by 1 plus the carry out of its
dummy byte (`$041C` ≠ 0). -/
def FlagpoleSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.ram 0x0E = ram 0x0E ∧
  (ram 0x1B ≠ 0x30 → t.regs.pc = 0xB8B5) ∧
  (sliding ram = true → slideDone ram = true → t.regs.pc = 0xB899) ∧
  (sliding ram = true → slideDone ram = false →
    t.regs.pc = 0xB8AC ∧ t.ram 0xD4 = ram 0xD4 + 1 + (bif ram 0x41C != 0 then 1 else 0)) ∧
  (ram 0x1B = 0x30 → sliding ram = false → t.regs.pc = 0xB8AC ∧ t.ram 0xD4 = ram 0xD4)

set_option maxHeartbeats 40000000 in
theorem flagpole_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB855 ≤ a && a ≤ 0xB8B5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x3855 flagpoleCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB855, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FlagpoleSummary ram t := by
  simp only [CodeAt, flagpoleCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xB855, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [47285, 47276, 47257]
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [FlagpoleSummary, sliding, slideDone]

/-- One update of the slide moves the flag down at most 2. -/
theorem flag_step_le (f d : UInt8) (h : f < 0xAA) :
    (f + 1 + (bif d != 0 then 1 else 0)).toNat ≤ f.toNat + 2 := by
  have h' := UInt8.lt_iff_toNat_lt.mp h
  simp only [UInt8.toNat_ofNat] at h'
  cases d != 0 <;> simp only [Bool.cond_true, Bool.cond_false, UInt8.toNat_add] <;> simp <;> omega

/-- From the flag's start `$30`, with at most 2 per update, `$AA` needs at least 61 updates. -/
theorem slide_steps (f : Nat → Nat) (h0 : f 0 = 0x30) (hs : ∀ i, f (i + 1) ≤ f i + 2) (k : Nat)
    (hk : 0xAA ≤ f k) : 61 ≤ k := by
  have : ∀ i, f i ≤ 0x30 + 2 * i := by
    intro i; induction i with
    | zero => omega
    | succ i ih => have := hs i; omega
  have := this k; omega

/-! ## `PlayerEndLevel`: the end of the castle walk -/

/-- `$B2E3`–`$B2F5`: `ChkStop`, `InCastle`. -/
def chkStopCode : List UInt8 :=
  smbPrg% 0xB2E3 19

/-- On to `RdyNextA` (`$B2F6`); the task goes 0 → 1 exactly when bit 0 of `$0490` is clear. -/
def ChkStopSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xB2F6 ∧
  t.ram 0x746 = (bif ram 0x490 &&& 1 == 0 && ram 0x746 == 0 then 1 else ram 0x746)

set_option maxHeartbeats 40000000 in
theorem chkStop_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xB2E3 ≤ a && a ≤ 0xB2F6) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x32E3 chkStopCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0xB2E3, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ ChkStopSummary ram t := by
  simp only [CodeAt, chkStopCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0xB2E3, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 45814
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [ChkStopSummary]

/-! ## `RunStarFlagObj` and its tasks -/

/-- `$D2D9`–`$D2E4`: up to `jsr JumpEngine`. -/
def starFlagCode : List UInt8 := smbPrg% 0xD2D9 12

/-- Task ≥ 5: to `StarFlagExit`'s `rts` (`$D311`). Else to the `jsr JumpEngine` (`$D2E5`) with the
task in `A`. The task byte is not written. -/
def StarFlagSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.ram 0x746 = ram 0x746 ∧
  (5 ≤ ram 0x746 → t.regs.pc = 0xD311) ∧
  (ram 0x746 < 5 → t.regs.pc = 0xD2E5 ∧ t.regs.a = ram 0x746)

set_option maxHeartbeats 40000000 in
theorem starFlag_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD2D9 ≤ a && a ≤ 0xD2E5 || a == 0xD311) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x52D9 starFlagCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD2D9, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ StarFlagSummary ram t := by
  simp only [CodeAt, starFlagCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD2D9, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [54033, 53989]
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [StarFlagSummary]

/-- `$D2F2`–`$D311`: `GameTimerFireworks`, `IncrementSFTask1`, `StarFlagExit`. -/
def fireworksCode : List UInt8 :=
  smbPrg% 0xD2F2 32

/-- Task + 1, to the `rts` (`$D311`). -/
def FireworksSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xD311 ∧ t.ram 0x746 = ram 0x746 + 1

set_option maxHeartbeats 40000000 in
theorem fireworks_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD2F2 ≤ a && a ≤ 0xD311) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x52F2 fireworksCode) (hI : (p &&& 4 == 0) = false)
    (hx : x < 0x80) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 14)).run ⟨⟨0xD2F2, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FireworksSummary ram t := by
  simp only [CodeAt, fireworksCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 14)).run ⟨⟨0xD2F2, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 54033
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [FireworksSummary]

/-- `$D30E`–`$D311` and `$D312`–`$D32E`: `IncrementSFTask1`, `StarFlagExit`, and
`AwardGameTimerPoints` up to `jsr DigitsMathRoutine` (`$D32E`). -/
def awardCode : List UInt8 :=
  smbPrg% 0xD30E 32

def clockZero (ram : UInt16 → UInt8) : Bool := ram 0x7F8 ||| ram 0x7F9 ||| ram 0x7FA == 0

/-- All three digits 0: task + 1, to the `rts`. Else to `jsr DigitsMathRoutine` (`$D32E`) with
`Y = $23` (the clock's last digit, `$07D7 + $23`), `DigitModifier+5` (`$0139`) = `$FF`, task kept. -/
def AwardSummary (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧
  (clockZero ram = true → t.regs.pc = 0xD311 ∧ t.ram 0x746 = ram 0x746 + 1) ∧
  (clockZero ram = false → t.regs.pc = 0xD32E ∧ t.ram 0x746 = ram 0x746 ∧ t.regs.y = 0x23 ∧
    t.ram 0x139 = 0xFF ∧ t.ram 0x7F8 = ram 0x7F8 ∧ t.ram 0x7F9 = ram 0x7F9 ∧ t.ram 0x7FA = ram 0x7FA)

set_option maxHeartbeats 40000000 in
theorem award_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD30E ≤ a && a ≤ 0xD32E) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x530E awardCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 14)).run ⟨⟨0xD312, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ AwardSummary ram t := by
  simp only [CodeAt, awardCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 14)).run ⟨⟨0xD312, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [54033, 54062]
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [AwardSummary, clockZero]

/-! ## `DigitsMathRoutine`, one digit -/

/-- `$8F68`–`$8F96`: `AddModLoop` through `CarryOne`. -/
def digitCode : List UInt8 :=
  smbPrg% 0x8F68 47

/-- The digit after adding modifier `md`: borrow (to 9) if negative, carry (−10) if ≥ 10. -/
def digitOut (md d : UInt8) : UInt8 :=
  let s := md + d
  bif s &&& 0x80 != 0 then 9 else bif 10 ≤ s then s - 10 else s

/-- The change to the previous modifier: −1 on a borrow, +1 on a carry. -/
def carryOut (md d : UInt8) : UInt8 :=
  let s := md + d
  bif s &&& 0x80 != 0 then 0xFF else bif 10 ≤ s then 1 else 0

def DigitSummary (x y : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  let md := ram (0x134 + x.toUInt16 &&& 0x7FF)
  let d := ram (0x7D7 + y.toUInt16 &&& 0x7FF)
  t.bad = false ∧ t.regs.x = x - 1 ∧ t.regs.y = y - 1 ∧
  t.regs.pc = (bif x == 0 then 0x8F7C else 0x8F68) ∧
  t.ram (0x7D7 + y.toUInt16 &&& 0x7FF) = digitOut md d ∧
  t.ram (0x133 + x.toUInt16 &&& 0x7FF) = ram (0x133 + x.toUInt16 &&& 0x7FF) + carryOut md d ∧
  (∀ i : UInt16, i ≠ 0x7D7 + y.toUInt16 &&& 0x7FF → i ≠ 0x133 + x.toUInt16 &&& 0x7FF → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem digitIter_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x0F68 digitCode) (hI : (p &&& 4 == 0) = false)
    (hx : x ≤ 5) (hy : y ≤ 0x28) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0x8F68, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ DigitSummary x y ram t := by
  simp only [CodeAt, digitCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 20)).run ⟨⟨0x8F68, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 36719
  all_goals
    intros
    sym_run hrun [hcode, hI] until [36712, 36732]
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [DigitSummary, digitOut, carryOut, ← and_assoc]
    refine ⟨?_, fun i h1 h2 => ?_⟩
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })

/-! ### The tally, in the model of one call

`DigitsMathRoutine` runs the body for `x = 5, …, 0` with `y = $23, …, $1E`: the clock's digits
`$07FA`, `$07F9`, `$07F8` take modifiers 5, 4, 3. With modifiers `0,0,0,0,0,$FF` (`award_reach`) and
BCD digits, the clock decreases by exactly one whenever it is not zero. -/

/-- The three clock digits (last first) after the body runs on them with modifiers `m5, m4, m3`,
each digit's carry going into the next modifier. -/
def clockAfter (d2 d1 d0 : UInt8) : UInt8 × UInt8 × UInt8 :=
  let m5 : UInt8 := 0xFF
  let e0 := digitOut m5 d0
  let m4 : UInt8 := 0 + carryOut m5 d0
  let e1 := digitOut m4 d1
  let m3 : UInt8 := 0 + carryOut m4 d1
  let e2 := digitOut m3 d2
  (e2, e1, e0)

def clockVal (d : UInt8 × UInt8 × UInt8) : Nat := 100 * d.1.toNat + 10 * d.2.1.toNat + d.2.2.toNat

set_option maxRecDepth 100000 in
/-- Every nonzero BCD clock goes down by exactly one per call. -/
theorem tally_model : ∀ a b c : Fin 10, (a.val, b.val, c.val) ≠ (0, 0, 0) →
    clockVal (clockAfter (UInt8.ofNat a) (UInt8.ofNat b) (UInt8.ofNat c)) + 1 =
      100 * a.val + 10 * b.val + c.val := by
  decide

/-- Hence a tally that ends with the clock at 0 took at least the clock's value in calls. -/
theorem tally_steps (c : Nat → Nat) (hs : ∀ i, c i ≤ c (i + 1) + 1) (k : Nat) (hk : c k = 0) :
    c 0 ≤ k := by
  have : ∀ i, c 0 ≤ c i + i := by
    intro i; induction i with
    | zero => omega
    | succ i ih => have := hs i; omega
  have := this k; omega

/-! ## Raising the star flag, and the last delay -/

/-- `$D34E`–`$D355`: `RaiseFlagSetoffFWorks`, the high case. -/
def raiseCode : List UInt8 := smbPrg% 0xD34E 11

/-- Star flag `Y` (`$CF + x`) at least `$72`: raised by one, on to `DrawStarFlag` (`$D365`), task
kept. Else to `SetoffF` (`$D359`), RAM untouched. -/
def RaiseSummary (x : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.ram 0x746 = ram 0x746 ∧
  (0x72 ≤ ram (0xCF + x.toUInt16) →
    t.regs.pc = 0xD365 ∧ t.ram (0xCF + x.toUInt16) = ram (0xCF + x.toUInt16) - 1) ∧
  (ram (0xCF + x.toUInt16) < 0x72 → t.regs.pc = 0xD359 ∧ t.ram = ram)

set_option maxHeartbeats 40000000 in
theorem raise_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD34E ≤ a && a ≤ 0xD359 || a == 0xD365) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x534E raiseCode) (hI : (p &&& 4 == 0) = false) (hx : x < 6) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD34E, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ RaiseSummary x ram t := by
  simp only [CodeAt, raiseCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD34E, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [54117, 54105]
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [RaiseSummary]

/-- From `$90`, one pixel per update, the star flag is below `$72` only after 31 updates; the task
moves on (at `DrawFlagSetTimer`) on the update after, so task 3 lasts at least 32 updates. -/
theorem raise_steps (f : Nat → Nat) (h0 : f 0 = 0x90) (hs : ∀ i, 0x72 ≤ f i → f (i + 1) + 1 = f i)
    (k : Nat) (hk : f k < 0x72) : 31 ≤ k := by
  have : ∀ i, i ≤ 31 → f i = 0x90 - i := by
    intro i; induction i with
    | zero => intro; omega
    | succ i ih => intro hi; have := hs i (by have := ih (by omega); omega); have := ih (by omega); omega
  rcases Nat.lt_or_ge k 31 with h | h
  · have := this k (by omega); omega
  · exact h

/-- `$D396`–`$D3AF`: `DrawFlagSetTimer` and `DelayToAreaEnd`, each after its `jsr DrawStarFlag`
returns (`$D399`, `$D3A5`). -/
def delayCode : List UInt8 :=
  smbPrg% 0xD396 26

/-- After `DrawFlagSetTimer`'s draw: `EnemyIntervalTimer + x` (`$0796 + x`) := 6, task + 1. -/
def SetTimerSummary (x : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.regs.pc = 0xD3A1 ∧ t.ram 0x746 = ram 0x746 + 1 ∧ t.ram (0x796 + x.toUInt16) = 6

set_option maxHeartbeats 40000000 in
theorem setTimer_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD396 ≤ a && a ≤ 0xD3AF) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5396 delayCode) (hI : (p &&& 4 == 0) = false) (hx : x < 6) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD399, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ SetTimerSummary x ram t := by
  simp only [CodeAt, delayCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xD399, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 54177
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [SetTimerSummary]

/-- After `DelayToAreaEnd`'s draw: the task goes 4 → 5 (via `IncrementSFTask2`, `$D39E`) only when
`$0796 + x` is 0 and `EventMusicBuffer` (`$07B1`) is 0; otherwise to an `rts` with RAM untouched. -/
def DelaySummary (x : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧
  (ram (0x796 + x.toUInt16) = 0 → ram 0x7B1 = 0 → t.regs.pc = 0xD3A1 ∧ t.ram 0x746 = ram 0x746 + 1) ∧
  (ram (0x796 + x.toUInt16) ≠ 0 ∨ ram 0x7B1 ≠ 0 → t.regs.pc = 0xD3AF ∧ t.ram = ram)

set_option maxHeartbeats 40000000 in
theorem delay_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xD396 ≤ a && a ≤ 0xD3AF) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5396 delayCode) (hI : (p &&& 4 == 0) = false) (hx : x < 6) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 8)).run ⟨⟨0xD3A5, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ DelaySummary x ram t := by
  simp only [CodeAt, delayCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 8)).run ⟨⟨0xD3A5, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until [54177, 54191]
  all_goals
    intros
    clear hcode
    subst hrun
    reach_finish [DelaySummary]

#print axioms flagpole_reach
#print axioms chkStop_reach
#print axioms starFlag_reach
#print axioms fireworks_reach
#print axioms award_reach
#print axioms digitIter_reach
#print axioms tally_model
#print axioms raise_reach
#print axioms setTimer_reach
#print axioms delay_reach

end Smb.Routine.FlagPost
