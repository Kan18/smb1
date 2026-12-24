import Smb.Data.ProofRom
import Smb.Slice.Frame41
import Smb.Routine.FlagTally

/-!
# `DigitsMathRoutine` for any digit row: what it writes

`FlagTally.digitsMath_reach` is the whole call with `Y = $23` (the clock). `GiveOneCoin` calls it with `Y = $11` (the
coin tally) and `Y = $0B` (the score). `digitsMath_reach_y`: for any `Y` from 5 to `$28`, the call writes only the
modifiers `$0133..$0139` (left 0) and the six digits `$07D7+Y-5 .. $07D7+Y`, and returns at `$8F86`.
-/

namespace Smb.Routine.BonusGiveCoin
open Smb Smb.Routine Smb.Routine.FlagPost Smb.Routine.FlagTally Smb.Symbolic

/-- The bytes a call with `Y = y` writes: the modifiers and the six digits ending at `$07D7 + y`. -/
def writtenY (y : UInt8) (i : UInt16) : Bool := inMods i || (digA (y - 5) ≤ i && i ≤ digA y)

theorem loopRam_frame_y (r : UInt16 → UInt8) (y : UInt8) (hy5 : 5 ≤ y) (hy : y ≤ 0x28) (i : UInt16)
    (h : writtenY y i = false) : loopRam 5 y 0 r i = r i := by
  simp only [writtenY, inMods, digA, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  have n : ∀ k : UInt8, k ≤ 5 → i ≠ digA (y - k) := by
    intro k hk he; subst he; simp only [digA] at h; revert h; bv_decide
  have c : ∀ k : UInt8, k ≤ 5 → i ≠ carA k := by
    intro k hk he; subst he; simp only [carA] at h; revert h; bv_decide
  have n0 := n 0 (by decide); have n1 := n 1 (by decide); have n2 := n 2 (by decide)
  have n3 := n 3 (by decide); have n4 := n 4 (by decide); have n5 := n 5 (by decide)
  have c0 := c 0 (by decide); have c1 := c 1 (by decide); have c2 := c 2 (by decide)
  have c3 := c 3 (by decide); have c4 := c 4 (by decide); have c5 := c 5 (by decide)
  have e0 : y - 0 = y := by bv_decide
  rw [e0] at n0
  have e2 : y - 1 - 1 = y - 2 := by bv_decide
  have e3 : y - 2 - 1 = y - 3 := by bv_decide
  have e4 : y - 3 - 1 = y - 4 := by bv_decide
  have e5 : y - 4 - 1 = y - 5 := by bv_decide
  simp only [loopRam, iterRam, Nat.reduceAdd, UInt8.reduceOfNat]
  simp only [e2, e3, e4, e5]
  simp only [n0, n1, n2, n3, n4, n5, c0, c1, c2, c3, c4, c5, UInt8.reduceOfNat, ite_false]

def DigitsPostY (y sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0x8F86 ∧
  (∀ i, inMods i = true → t.ram i = 0) ∧
  (∀ i, writtenY y i = false → t.ram i = ram i)

set_option maxHeartbeats 4000000 in
/-- **`DigitsMathRoutine` with `Y` from 5 to `$28`** writes only the modifiers (left 0) and its six digits. -/
theorem digitsMath_reach_y (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F96) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (hy5 : 5 ≤ y) (hy : y ≤ 0x28)
    (hpro : CodeAt prg 0x0F5F prologueCode) (hdig : CodeAt prg 0x0F68 digitCode)
    (hera : CodeAt prg 0x0F7C eraseCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 149)).run ⟨⟨0x8F5F, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ DigitsPostY y sp ram prg t := by
  have hs1 : ∀ a : UInt16, (0x8F5F ≤ a && a ≤ 0x8F68 || a == 0x8F7C) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  have hs2 : ∀ a : UInt16, (0x8F68 ≤ a && a ≤ 0x8F96) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  have hs3 : ∀ a : UInt16, (0x8F7C ≤ a && a ≤ 0x8F86) = true → a ≠ stop := by
    intro a h; apply hstop
    revert h; bv_decide
  by_cases hop : ram 0x770 = 0
  · exact reach_mono (by omega) (fun m => reach_trans (stop := stop) (K1 := 4) (K2 := 25)
      (s := ⟨⟨0x8F5F, a, x, y, sp, p⟩, ram, prg, cyc, false⟩)
      (P := ProPost y sp ram prg) (Q := DigitsPostY y sp ram prg)
      (fun m => pro_base stop hs1 m a x y sp p ram prg cyc hpro hI)
      (by
        rintro t ⟨hb, hpr, hs, hI', -, hz, -, hr⟩ m'
        obtain ⟨j, u, e, hf, hpc, hur⟩ := erase_reach stop hs3 sp prg hera t ⟨hb, hpr, hs, hI'⟩ (hz hop) m'
        refine ⟨j, u, e, hf, hpc, ?_, ?_⟩
        · intro i hi; rw [hur]; simp [eraseRam, hi]
        · intro i hi; simp only [writtenY, Bool.or_eq_false_iff] at hi
          rw [hur]; simp [eraseRam, hi.1, hr]) m) m
  · have hloop : ∀ t, ProPost y sp ram prg t → ∀ m', ∃ j u,
        ((CPU.runTo (σ := Plain) stop (m' + (120 + 25))).run t).2 = ((CPU.runTo stop (j + m')).run u).2 ∧
          DigitsPostY y sp ram prg u := by
      rintro t ⟨hb, hpr, hs, hI', hty, -, hnz, hr⟩ m'
      obtain ⟨hpc, hx⟩ := hnz hop
      have htr : t.ram = ram := funext hr
      exact reach_trans (stop := stop) (K1 := 120) (K2 := 25) (s := t)
        (P := fun u => Frame sp prg u ∧ u.regs.pc = 0x8F7C ∧ u.ram = loopRam 5 y 0 ram)
        (Q := DigitsPostY y sp ram prg)
        (fun m => by
          have hy5' : 5 ≤ t.regs.y.toNat := by
            rw [hty]; have := UInt8.le_iff_toNat_le.mp hy5; simpa using this
          obtain ⟨j, u, e, hf, hpc', hur⟩ := loop_reach stop hs2 sp prg hdig 5 (Nat.le_refl _) t
            ⟨hb, hpr, hs, hI'⟩ hpc (by rw [hx]; rfl) hy5' (by rw [hty]; exact hy) m
          exact ⟨j, u, e, hf, hpc', by rw [hur, hty, htr]⟩)
        (by
          rintro u ⟨hf, hpc', hur⟩ m''
          obtain ⟨j, w, e, hfw, hpcw, hwr⟩ := erase_reach stop hs3 sp prg hera u hf hpc' m''
          refine ⟨j, w, e, hfw, hpcw, ?_, ?_⟩
          · intro i hi; rw [hwr]; simp [eraseRam, hi]
          · intro i hi
            have hi' := hi; simp only [writtenY, Bool.or_eq_false_iff] at hi'
            rw [hwr]; simp only [eraseRam, hi'.1]; rw [hur]; exact loopRam_frame_y ram y hy5 hy i hi)
        m'
    exact reach_mono (by omega) (fun m => reach_trans (stop := stop) (K1 := 4) (K2 := 120 + 25)
      (s := ⟨⟨0x8F5F, a, x, y, sp, p⟩, ram, prg, cyc, false⟩)
      (P := ProPost y sp ram prg) (Q := DigitsPostY y sp ram prg)
      (fun m => pro_base stop hs1 m a x y sp p ram prg cyc hpro hI) hloop m) m

/-! ## `GiveOneCoin`, piece by piece

Each piece runs from a literal state at its first PC to the next call's entry or the next `rts`. -/

/-- `$BBF8`–`$BC48`: the offset tables, `GiveOneCoin` … `UpdateNumber`'s `rts`. -/
def gocCode : List UInt8 :=
  smbPrg% 0xBBF8 81

def stk (sp : UInt8) (k : UInt8) : UInt16 := 0x100 ||| (sp - k).toUInt16

/-- After `GiveOneCoin`'s head (`$BBFE`–`$BC09`): at `DigitsMathRoutine` with `Y = $17`. -/
def G1Post (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp - 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F5F ∧
    t.regs.y = 0x17 ∧ t.ram (stk sp 0) = 0xBC ∧ t.ram (stk sp 1) = 0x0B) ∧
  (∀ i : UInt16, i ≠ 0x139 → i ≠ stk sp 0 → i ≠ stk sp 1 → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem g1_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xBBFE ≤ a && a ≤ 0xBC09 || a == 0x8F5F) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x3BF8 gocCode) (hI : (p &&& 4 == 0) = false) (hcp : ram 0x753 = 0) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xBBFE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G1Post sp ram prg t := by
  simp only [CodeAt, gocCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xBBFE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI, hcp] until 36703
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G1Post, stk, ← and_assoc]
    refine ⟨?_, fun i h1 h2 h3 => ?_⟩
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })
    · (try sym_exec [bne])
      fun_congr
      bv_decide (config := { enums := false })


def sk (s : UInt8) (k : UInt8) : UInt16 := 0x100 ||| (s + k).toUInt16

/-- After `DigitsMathRoutine`'s `rts` to `$BC0C`: the coin tally, the 1-up test, `CoinPoints`, at the second call.
`s` is `S` at the `rts`. -/
def G2Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F5F ∧
    t.regs.y = 0x0B ∧ t.ram (sk s 2) = 0xBC ∧ t.ram (sk s 1) = 0x2F ∧ t.ram 0x138 = 2) ∧
  (∀ i : UInt16, i ≠ 0x138 → i ≠ 0x75E → i ≠ 0x75A → i ≠ 0xFE → i ≠ sk s 2 → i ≠ sk s 1 → t.ram i = ram i)

theorem rts_of_era {prg : UInt16 → UInt8} (hera : CodeAt prg 0x0F7C eraseCode) : prg 0x0F86 = 0x60 := by
  simp only [CodeAt, eraseCode, UInt16.reduceAdd] at hera
  exact hera.2.2.2.2.2.2.2.2.2.2.1

set_option maxHeartbeats 40000000 in
theorem g2_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8F86 || 0xBC0C ≤ a && a ≤ 0xBC2D || a == 0x8F5F) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x3BF8 gocCode) (hrts : prg 0x0F86 = 0x60) (hI : (p &&& 4 == 0) = false)
    (hcp : ram 0x753 = 0) (hs : 0x40 ≤ s) (h2 : ram (sk s 2) = 0xBC) (h1 : ram (sk s 1) = 0x0B) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 16)).run ⟨⟨0x8F86, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G2Post s ram prg t := by
  simp only [CodeAt, gocCode, UInt16.reduceAdd] at hcode
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x0B := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide

  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 16)).run ⟨⟨0x8F86, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hrts, hI, hcp, m1, m2, m2'] until 36703
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G2Post, sk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 h4 h5 h6 => ?_⟩
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- `$8EF4`–`$8F5E`: `StatusBarData`, `StatusBarOffset`, `PrintStatusBarNumbers`, `OutputNumbers`. -/
def outCode : List UInt8 :=
  smbPrg% 0x8EF4 107

/-- After the second `DigitsMathRoutine`'s `rts` to `$BC30`: `jsr PrintStatusBarNumbers` with `A = 2`, its
`sta $00` and `jsr OutputNumbers`. `s` is `S` at the `rts`. -/
def G3Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s - 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F11 ∧
    t.regs.a = 2 ∧ t.ram (sk s 2) = 0xBC ∧ t.ram (sk s 1) = 0x38 ∧ t.ram (sk s 0) = 0x8F ∧
    t.ram (sk s 0xFF) = 0x0A ∧ t.ram 0 = 2) ∧
  (∀ i : UInt16, i ≠ 0 → i ≠ sk s 2 → i ≠ sk s 1 → i ≠ sk s 0 → i ≠ sk s 0xFF → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem g3_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8F86 || 0xBC30 ≤ a && a ≤ 0xBC36 || 0x8F06 ≤ a && a ≤ 0x8F08 || a == 0x8F11) = true →
      a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hrts : prg 0x0F86 = 0x60)
    (hI : (p &&& 4 == 0) = false) (hcp : ram 0x753 = 0) (hs : 0x40 ≤ s)
    (h2 : ram (sk s 2) = 0xBC) (h1 : ram (sk s 1) = 0x2F) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0x8F86, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G3Post s ram prg t := by
  simp only [CodeAt, gocCode, outCode, UInt16.reduceAdd] at hcode hout
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x2F := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0x8F86, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hout, hrts, hI, hcp, m1, m2, m2'] until 36625
  all_goals
    intros
    clear hcode hout
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G3Post, sk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 h4 h5 => ?_⟩
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- Where `OutputNumbers` may write: scratch `$02`, `$03`, the VRAM buffer page, and its `pha`'s stack cell. -/
def outW (s : UInt8) (i : UInt16) : Bool := i == 2 || i == 3 || (0x300 ≤ i && i ≤ 0x3FF) || i == sk s 0

/-- `OutputNumbers` (`$8F11`) with `A = 2` (the coin tally, two digits), and its `rts` to `$8F0B`. -/
def G4Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s + 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F0B ∧
    t.ram 0x300 = ram 0x300 + 5) ∧
  (∀ i : UInt16, outW s i = false → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem g4_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8F0B || 0x8F11 ≤ a && a ≤ 0x8F5E) = true → a ≠ stop)
    (m : Nat) (x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hout : CodeAt prg 0x0EF4 outCode) (hI : (p &&& 4 == 0) = false) (hv : ram 0x300 ≤ 0xE0)
    (h2 : ram (sk s 2) = 0x8F) (h1 : ram (sk s 1) = 0x0A) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0x8F11, 2, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G4Post s ram prg t := by
  simp only [CodeAt, outCode, UInt16.reduceAdd] at hout
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x0A := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0x8F := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0x8F := by rw [← h2]; congr 1; bv_decide
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0x8F11, 2, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hout, hI, m1, m2, m2'] until 36619
  all_goals
    intros
    clear hout
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G4Post, outW, sk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- From `$8F0B`: `lda $00` (2), the shift to 0, and `OutputNumbers` with it (the score, six digits), to its `rts`. -/
def G5Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8F5E ∧
    t.ram 0x300 = ram 0x300 + 9) ∧
  (∀ i : UInt16, outW s i = false → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem g5_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8F0B ≤ a && a ≤ 0x8F5E) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hout : CodeAt prg 0x0EF4 outCode) (hI : (p &&& 4 == 0) = false) (hv : ram 0x300 ≤ 0xE5)
    (h0 : ram 0 = 2) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 80)).run ⟨⟨0x8F0B, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G5Post s ram prg t := by
  simp only [CodeAt, outCode, UInt16.reduceAdd] at hout
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 80)).run ⟨⟨0x8F0B, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hout, hI, h0] until 36702
  all_goals
    intros
    clear hout
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G5Post, outW, sk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- The `rts` to `$BC39` and `UpdateNumber`'s zero suppression, to `GiveOneCoin`'s `rts` (`$BC48`). -/
def G6Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s + 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xBC48) ∧
  (∀ i : UInt16, (0x2FB ≤ i && i ≤ 0x3FF) = false → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem g6_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8F5E || 0xBC39 ≤ a && a ≤ 0xBC48) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode)
    (hI : (p &&& 4 == 0) = false) (hv : ram 0x300 ≤ 0xEE)
    (h2 : ram (sk s 2) = 0xBC) (h1 : ram (sk s 1) = 0x38) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0x8F5E, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ G6Post s ram prg t := by
  simp only [CodeAt, gocCode, outCode, UInt16.reduceAdd] at hcode hout
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x38 := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0xBC := by rw [← h2]; congr 1; bv_decide
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 10)).run ⟨⟨0x8F5E, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hout, hI, m1, m2, m2'] until 48200
  all_goals
    intros
    clear hcode hout
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [G6Post]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun i hi => ?_⟩
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))
    · (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-! ## The whole of `GiveOneCoin` -/

/-- A reach statement: from `s`, within `K` more steps, a state satisfying `P` (the run to `stop` agrees). -/
def Reach (stop : UInt16) (K : Nat) (s : Plain) (P : Plain → Prop) : Prop :=
  ∀ m, ∃ j t, ((CPU.runTo (σ := Plain) stop (m + K)).run s).2 = ((CPU.runTo stop (j + m)).run t).2 ∧ P t

theorem Reach.imp {stop : UInt16} {K : Nat} {s : Plain} {P Q : Plain → Prop} (h : Reach stop K s P)
    (hpq : ∀ t, P t → Q t) : Reach stop K s Q := fun m => by
  obtain ⟨j, t, e, p⟩ := h m; exact ⟨j, t, e, hpq t p⟩

theorem Reach.trans {stop : UInt16} {K1 K2 : Nat} {s : Plain} {P Q : Plain → Prop} (h1 : Reach stop K1 s P)
    (h2 : ∀ t, P t → Reach stop K2 t Q) : Reach stop (K1 + K2) s Q :=
  reach_trans (P := P) h1 h2

/-- What `GiveOneCoin` may write: the coin and score digits with the modifiers, `CoinTally` (`$075E`),
`NumberofLives` (`$075A`), `Square2SoundQueue` (`$FE`), scratch `$00`, `$02`, `$03`, the VRAM buffer page with the
five bytes below it (`UpdateNumber`'s zero suppression), and five stack bytes from `S` down. -/
def gocW (sp : UInt8) (i : UInt16) : Bool :=
  writtenY 0x17 i || writtenY 0x0B i || i == 0x75E || i == 0x75A || i == 0xFE || i == 0 || i == 2 || i == 3 ||
  (0x2FB ≤ i && i ≤ 0x3FF) || i == sk sp 0 || i == sk sp 0xFF || i == sk sp 0xFE || i == sk sp 0xFD ||
  i == sk sp 0xFC

def Keep (sp : UInt8) (R : UInt16 → UInt8) (t : Plain) : Prop := ∀ i, gocW sp i = false → t.ram i = R i

def GocPost (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xBC48 ∧ Keep sp R t

def SA (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F5F ∧ t.regs.y = 0x17 ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x0B ∧
  t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ Keep sp R t
def SB (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F86 ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x0B ∧
  t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ Keep sp R t
def SC (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F5F ∧ t.regs.y = 0x0B ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x2F ∧
  t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ Keep sp R t
def SD (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F86 ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x2F ∧
  t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ Keep sp R t
def SE (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 4) prg t ∧ t.regs.pc = 0x8F11 ∧ t.regs.a = 2 ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x38 ∧
  t.ram (sk sp 0xFE) = 0x8F ∧ t.ram (sk sp 0xFD) = 0x0A ∧ t.ram 0 = 2 ∧ t.ram 0x300 = R 0x300 ∧ Keep sp R t
def SF (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F0B ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x38 ∧
  t.ram 0 = 2 ∧ t.ram 0x300 = R 0x300 + 5 ∧ Keep sp R t
def SG (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8F5E ∧ t.ram (sk sp 0) = 0xBC ∧ t.ram (sk sp 0xFF) = 0x38 ∧
  t.ram 0x300 = R 0x300 + 14 ∧ Keep sp R t

/-- Facts about `gocW` for `bv_decide` (unfolding it in the goal and in `h`). -/
syntax "goc_bv" (ident)? : tactic
macro_rules
  | `(tactic| goc_bv $h:ident) => `(tactic| (
      simp only [gocW, writtenY, inMods, digA, sk, stk, outW, Bool.or_eq_false_iff] at $h:ident ⊢
      bv_decide (config := { enums := false })))
  | `(tactic| goc_bv) => `(tactic| (
      simp only [gocW, writtenY, inMods, digA, sk, stk, outW, Bool.or_eq_false_iff]
      bv_decide (config := { enums := false })))

/-- The PCs `GiveOneCoin` runs through. -/
def gocPcs (a : UInt16) : Bool := (0xBBFE ≤ a && a ≤ 0xBC48) || (0x8F06 ≤ a && a ≤ 0x8F96)

set_option linter.unusedSectionVars false

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, gocPcs a = true → a ≠ stop) (sp : UInt8) (R prg : UInt16 → UInt8)
  (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
  (hdig : CodeAt prg 0x0F68 digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ sp)
  (hv : R 0x300 ≤ 0xE0)
include hstop hgoc hout hpro hdig hera hsp hv

theorem stepA (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) (hcp : R 0x753 = 0) :
    Reach stop 6 ⟨⟨0xBBFE, a, x, y, sp, p⟩, R, prg, cyc, false⟩ (SA sp R prg) := by
  intro m
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, hy, h0, h1⟩, hfr⟩ :=
    g1_base stop (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x y sp p R prg cyc hgoc hI hcp
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, hy, ?_, ?_, ?_, ?_, ?_⟩
  · have : sk sp 0 = stk sp 0 := by unfold sk stk; bv_decide
    rw [this, h0]
  · have : sk sp 0xFF = stk sp 1 := by unfold sk stk; bv_decide
    rw [this, h1]
  · rw [hfr 0x753 (by decide) (by unfold stk; bv_decide) (by unfold stk; bv_decide)]; exact hcp
  · rw [hfr 0x300 (by decide) (by unfold stk; bv_decide) (by unfold stk; bv_decide)]
  · intro i hi
    exact hfr i (by goc_bv hi) (by goc_bv hi) (by goc_bv hi)

theorem stepB : ∀ t, SA sp R prg t → Reach stop 149 t (SB sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, hy, h0, h1, hcp, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc hy h0 h1 hcp h3 hk ⊢
  subst hb hpr hs hpc hy
  obtain ⟨j, u, e, hf, hpc', -, hfr⟩ := digitsMath_reach_y stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x 0x17 (sp - 2) p ram prg' cyc
    (by decide) (by decide) hpro hdig hera hI
  refine ⟨j, u, e, hf, hpc', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr (sk sp 0) (by goc_bv)]; exact h0
  · rw [hfr (sk sp 0xFF) (by goc_bv)]; exact h1
  · rw [hfr 0x753 (by decide)]; exact hcp
  · rw [hfr 0x300 (by decide)]; exact h3
  · intro i hi; rw [hfr i (by goc_bv hi)]; exact hk i hi

theorem stepC : ∀ t, SB sp R prg t → Reach stop 16 t (SC sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, hcp, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 hcp h3 hk ⊢
  subst hb hpr hs hpc
  have e2 : sk (sp - 2) 2 = sk sp 0 := by unfold sk; bv_decide
  have e1 : sk (sp - 2) 1 = sk sp 0xFF := by unfold sk; bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, hy, h0', h1', h138⟩, hfr⟩ := g2_base stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hgoc
    (rts_of_era hera) hI hcp (by bv_decide) (by rw [e2]; exact h0) (by rw [e1]; exact h1)
  rw [e2] at h0'; rw [e1] at h1'
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, hy, h0', h1', ?_, ?_, ?_⟩
  · rw [hfr 0x753 (by decide) (by decide) (by decide) (by decide) (by rw [e2]; goc_bv) (by rw [e1]; goc_bv)]; exact hcp
  · rw [hfr 0x300 (by decide) (by decide) (by decide) (by decide) (by rw [e2]; goc_bv) (by rw [e1]; goc_bv)]; exact h3
  · intro i hi
    rw [hfr i (by goc_bv hi) (by goc_bv hi) (by goc_bv hi) (by goc_bv hi) (by rw [e2]; goc_bv hi) (by rw [e1]; goc_bv hi)]
    exact hk i hi

theorem stepD : ∀ t, SC sp R prg t → Reach stop 149 t (SD sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, hy, h0, h1, hcp, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc hy h0 h1 hcp h3 hk ⊢
  subst hb hpr hs hpc hy
  obtain ⟨j, u, e, hf, hpc', -, hfr⟩ := digitsMath_reach_y stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x 0x0B (sp - 2) p ram prg' cyc
    (by decide) (by decide) hpro hdig hera hI
  refine ⟨j, u, e, hf, hpc', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr (sk sp 0) (by goc_bv)]; exact h0
  · rw [hfr (sk sp 0xFF) (by goc_bv)]; exact h1
  · rw [hfr 0x753 (by decide)]; exact hcp
  · rw [hfr 0x300 (by decide)]; exact h3
  · intro i hi; rw [hfr i (by goc_bv hi)]; exact hk i hi

theorem stepE : ∀ t, SD sp R prg t → Reach stop 10 t (SE sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, hcp, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 hcp h3 hk ⊢
  subst hb hpr hs hpc
  have e2 : sk (sp - 2) 2 = sk sp 0 := by unfold sk; bv_decide
  have e1 : sk (sp - 2) 1 = sk sp 0xFF := by unfold sk; bv_decide
  have e0 : sk (sp - 2) 0 = sk sp 0xFE := by unfold sk; bv_decide
  have eF : sk (sp - 2) 0xFF = sk sp 0xFD := by unfold sk; bv_decide
  have es : sp - 2 - 2 = sp - 4 := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, ha, h0', h1', h2', h3', hz⟩, hfr⟩ := g3_base stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hgoc hout
    (rts_of_era hera) hI hcp (by bv_decide) (by rw [e2]; exact h0) (by rw [e1]; exact h1)
  rw [e2] at h0'; rw [e1] at h1'; rw [e0] at h2'; rw [eF] at h3'; rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ha, h0', h1', h2', h3', hz, ?_, ?_⟩
  · rw [hfr 0x300 (by decide) (by rw [e2]; goc_bv) (by rw [e1]; goc_bv) (by rw [e0]; goc_bv) (by rw [eF]; goc_bv)]
    exact h3
  · intro i hi
    rw [hfr i (by goc_bv hi) (by rw [e2]; goc_bv hi) (by rw [e1]; goc_bv hi) (by rw [e0]; goc_bv hi) (by rw [eF]; goc_bv hi)]
    exact hk i hi

theorem stepF : ∀ t, SE sp R prg t → Reach stop 60 t (SF sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, ha, h0, h1, h2, h3, hz, h300, hk⟩ m
  dsimp only at hb hpr hs hI hpc ha h0 h1 h2 h3 hz h300 hk ⊢
  subst hb hpr hs hpc ha
  have e2 : sk (sp - 4) 2 = sk sp 0xFE := by unfold sk; bv_decide
  have e1 : sk (sp - 4) 1 = sk sp 0xFD := by unfold sk; bv_decide
  have es : sp - 4 + 2 = sp - 2 := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, h300'⟩, hfr⟩ := g4_base stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m x y (sp - 4) p ram prg' cyc hout hI
    (by rw [h300]; exact hv) (by rw [e2]; exact h2) (by rw [e1]; exact h3)
  rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr (sk sp 0) (by goc_bv)]; exact h0
  · rw [hfr (sk sp 0xFF) (by goc_bv)]; exact h1
  · rw [hfr 0 (by goc_bv)]; exact hz
  · rw [h300', h300]
  · intro i hi; rw [hfr i (by goc_bv hi)]; exact hk i hi

theorem stepG : ∀ t, SF sp R prg t → Reach stop 80 t (SG sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, hz, h300, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 hz h300 hk ⊢
  subst hb hpr hs hpc
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, h300'⟩, hfr⟩ := g5_base stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hout hI
    (by rw [h300]; revert hv; bv_decide) hz
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hfr (sk sp 0) (by goc_bv)]; exact h0
  · rw [hfr (sk sp 0xFF) (by goc_bv)]; exact h1
  · rw [h300', h300]; bv_decide
  · intro i hi; rw [hfr i (by goc_bv hi)]; exact hk i hi

theorem stepH : ∀ t, SG sp R prg t → Reach stop 10 t (GocPost sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, h300, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 h300 hk ⊢
  subst hb hpr hs hpc
  have e2 : sk (sp - 2) 2 = sk sp 0 := by unfold sk; bv_decide
  have e1 : sk (sp - 2) 1 = sk sp 0xFF := by unfold sk; bv_decide
  have es : sp - 2 + 2 = sp := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc⟩, hfr⟩ := g6_base stop
    (fun a h => hstop a (by revert h; unfold gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hgoc hout hI
    (by rw [h300]; revert hv; bv_decide) (by rw [e2]; exact h0) (by rw [e1]; exact h1)
  rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_⟩
  intro i hi; rw [hfr i (by goc_bv hi)]; exact hk i hi

/-- **`GiveOneCoin`** (`$BBFE`), with `CurrentPlayer` 0, `S ≥ $44` (the stack clear of the digit modifiers) and
`VRAM_Buffer1_Offset ≤ $E0`, runs to its `rts` (`$BC48`) with `S` restored, writing only `gocW`. -/
theorem giveOneCoin (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) (hcp : R 0x753 = 0) :
    Reach stop 480 ⟨⟨0xBBFE, a, x, y, sp, p⟩, R, prg, cyc, false⟩ (GocPost sp R prg) :=
  (((((((stepA stop hstop sp R prg hgoc hout hpro hdig hera hsp hv a x y p cyc hI hcp).trans
    (stepB stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepC stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepD stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepE stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepF stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepG stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)).trans
    (stepH stop hstop sp R prg hgoc hout hpro hdig hera hsp hv)

end

/-! ## The bytes are the ROM's -/

theorem goc_rom : CodeAt FlagTally.rom 0x3BF8 gocCode := codeAt_of_matches _ _ _ (by native_decide)
theorem out_rom : CodeAt FlagTally.rom 0x0EF4 outCode := codeAt_of_matches _ _ _ (by native_decide)

#print axioms giveOneCoin

end Smb.Routine.BonusGiveCoin
