import Smb.Data.ProofRom
import Smb.Routine.BonusGiveCoin
import Smb.Routine.BonusCoinPath

/-!
# `HandleCoinMetatile` (`$DE05`): a coin taken by the background collision

```
HandleCoinMetatile: jsr ErACM; inc CoinTallyFor1Ups; jmp GiveOneCoin
ErACM:              ldy $02; lda #0; sta ($06),y; jmp RemoveCoin_Axe
```

Three pieces, chained with `BonusGiveCoin.Reach`:

* `hcA_base`: `$DE05`–`$8A4D`, the `jsr` and `ErACM`. The probed cell `erAddr` (`($06),$02`) becomes 0.
* `b1_base`…`b4_base`: `RemoveCoin_Axe` and `PutBlockMetatile` (`$8A4D`), split at `$8ACB` (address computed),
  `$8B07` (its `rts`) and `$8A60` (`RemoveCoin_Axe`'s `rts`), then `inc $0748` and `jmp GiveOneCoin`. Writes scratch
  `$00`–`$05`, the VRAM buffer `$0340`–`$034B`, `$0773`, `$0748` and two stack bytes. (One symbolic run for all of it
  peaks near 5 GB; split, each piece stays under 2 GB.)
* `BonusGiveCoin.giveOneCoin`, to its `rts` (`$BC48`).

**`handleCoin`**: from `$DE05`, with `CurrentPlayer` 0, `S ≥ $44`, `VRAM_Buffer1_Offset ≤ $E0` and the probed cell in
the block buffer (`$0500`–`$069F`), the run reaches `$BC48` with `S` as at entry, not `bad`, the probed cell 0, and
every byte outside `hcW` (scratch, VRAM buffer page, coin and score digits, the coin and life counters, the sound
queue, stack below `S`) unchanged.

**`handleCoin_cells`**: so every cell of `BonusAbs.tCells` (Mario's physics state as the terrain model reads it) and
every block-buffer cell other than the coin's is as it was.
-/

namespace Smb.Routine.BonusHandleCoin
open Smb Smb.Routine Smb.Routine.FlagPost Smb.Routine.FlagTally Smb.Symbolic Smb.Routine.BonusGiveCoin
  Smb.Routine.BonusCoinPath

/-- `HandleCoinMetatile`, `$DE05`–`$DE0D`. -/
def hcCode : List UInt8 := smbPrg% 0xDE05 9

/-- The block buffer, `$0500`–`$069F`. -/
def inBuf (i : UInt16) : Bool := 0x500 ≤ i && i ≤ 0x69F

/-- After the `jsr` and `ErACM`: at `RemoveCoin_Axe`. -/
def HAPost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp - 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8A4D ∧
    t.ram (sk sp 0) = 0xDE ∧ t.ram (sk sp 0xFF) = 0x07 ∧ t.ram (erAddr ram) = 0) ∧
  (∀ i : UInt16, i ≠ erAddr ram → i ≠ sk sp 0 → i ≠ sk sp 0xFF → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem hcA_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0xDE05 || 0xDE1C ≤ a && a ≤ 0xDE22 || a == 0x8A4D) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hhc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hI : (p &&& 4 == 0) = false)
    (hsp : 0x44 ≤ sp) (heb : inBuf (erAddr ram) = true) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xDE05, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ HAPost sp ram prg t := by
  simp only [CodeAt, hcCode, erCode, UInt16.reduceAdd] at hhc her
  simp only [inBuf, erAddr, Bool.and_eq_true, decide_eq_true_eq] at heb
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xDE05, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hhc, her, hI] until 35405
  all_goals
    intros
    clear hhc her
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [HAPost, sk, erAddr]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 => ?_⟩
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

/-- `RemoveCoin_Axe`'s head, its `jsr PutBlockMetatile` and the metatile's address computation (`$8A4D`–`$8ACB`):
writes scratch `$00`–`$05` and the return address. -/
def B1Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s - 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8ACB ∧
    t.ram 1 = 0x41 ∧ t.ram (sk s 0) = 0x8A ∧ t.ram (sk s 0xFF) = 0x5A) ∧
  (∀ i : UInt16, 5 < i → i ≠ sk s 0 → i ≠ sk s 0xFF → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem b1_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8A4D ≤ a && a ≤ 0x8A58 || 0x8A97 ≤ a && a ≤ 0x8ACB) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hrc : CodeAt prg 0x0A4D rcCode) (hpb : CodeAt prg 0x0A97 pbCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0x8A4D, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ B1Post s ram prg t := by
  simp only [CodeAt, rcCode, pbCode, UInt16.reduceAdd] at hrc hpb
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0x8A4D, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hrc, hpb, hI] until 35531
  all_goals
    intros
    clear hrc hpb
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [B1Post, sk]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 => ?_⟩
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

/-- `PutBlockMetatile`'s copy into the VRAM buffer (`$8ACB`–`$8B07`), with `$01 = $41`: writes `$0340`–`$034B`. -/
def B2Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8B07) ∧
  (∀ i : UInt16, (0x340 ≤ i && i ≤ 0x34B) = false → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem b2_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (0x8ACB ≤ a && a ≤ 0x8B07) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hpb : CodeAt prg 0x0A97 pbCode) (hI : (p &&& 4 == 0) = false) (h01 : ram 1 = 0x41) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0x8ACB, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ B2Post s ram prg t := by
  simp only [CodeAt, pbCode, UInt16.reduceAdd] at hpb
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0x8ACB, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hpb, hI, h01] until 35591
  all_goals
    intros
    clear hpb
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [B2Post]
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

/-- `PutBlockMetatile`'s `rts` to `$8A5B`, `lda #6; sta $0773`, to `RemoveCoin_Axe`'s `rts` (`$8A60`). -/
def B3Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s + 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0x8A60) ∧
  (∀ i : UInt16, i ≠ 0x773 → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem b3_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8B07 || 0x8A5A ≤ a && a ≤ 0x8A60) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hrc : CodeAt prg 0x0A4D rcCode) (hpb : CodeAt prg 0x0A97 pbCode) (hI : (p &&& 4 == 0) = false)
    (h2 : ram (sk s 2) = 0x8A) (h1 : ram (sk s 1) = 0x5A) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0x8B07, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ B3Post s ram prg t := by
  simp only [CodeAt, rcCode, pbCode, UInt16.reduceAdd] at hrc hpb
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x5A := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0x8A := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0x8A := by rw [← h2]; congr 1; bv_decide
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0x8B07, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hrc, hpb, hI, m1, m2, m2'] until 35424
  all_goals
    intros
    clear hrc hpb
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [B3Post]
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

/-- `RemoveCoin_Axe`'s `rts` to `$DE08`, `inc CoinTallyFor1Ups`, `jmp GiveOneCoin`. -/
def B4Post (s : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = s + 2 ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xBBFE) ∧
  (∀ i : UInt16, i ≠ 0x748 → t.ram i = ram i)

set_option maxHeartbeats 40000000 in
theorem b4_base (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0x8A60 || 0xDE08 ≤ a && a ≤ 0xDE0B || a == 0xBBFE) = true → a ≠ stop)
    (m : Nat) (a x y s p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hhc : CodeAt prg 0x5E05 hcCode) (hrc : CodeAt prg 0x0A4D rcCode) (hI : (p &&& 4 == 0) = false)
    (h2 : ram (sk s 2) = 0xDE) (h1 : ram (sk s 1) = 0x07) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0x8A60, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ B4Post s ram prg t := by
  simp only [CodeAt, hcCode, rcCode, UInt16.reduceAdd] at hhc hrc
  simp only [sk] at h1 h2
  have m1 : ram ((256 ||| (s + 1).toUInt16) &&& 2047) = 0x07 := by rw [← h1]; congr 1; bv_decide
  have m2 : ram ((256 ||| (s + 2).toUInt16) &&& 2047) = 0xDE := by rw [← h2]; congr 1; bv_decide
  have m2' : ram ((256 ||| (s + 1 + 1).toUInt16) &&& 2047) = 0xDE := by rw [← h2]; congr 1; bv_decide
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0x8A60, a, x, y, s, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hhc, hrc, hI, m1, m2, m2'] until 48126
  all_goals
    intros
    clear hhc hrc
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [B4Post]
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

/-! ## The whole of `HandleCoinMetatile` -/

/-- What `HandleCoinMetatile` may write besides the coin's cell: `GiveOneCoin`'s bytes (`gocW`), scratch `$00`–`$05`,
`$0773`, `CoinTallyFor1Ups` (`$0748`). -/
def hcW (sp : UInt8) (i : UInt16) : Bool := i ≤ 5 || i == 0x773 || i == 0x748 || gocW sp i

def KeepH (sp : UInt8) (R : UInt16 → UInt8) (t : Plain) : Prop :=
  ∀ i, i ≠ erAddr R → hcW sp i = false → t.ram i = R i

def HcPost (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xBC48 ∧ t.ram (erAddr R) = 0 ∧ KeepH sp R t

def SH1 (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8A4D ∧ t.ram (sk sp 0) = 0xDE ∧ t.ram (sk sp 0xFF) = 0x07 ∧
  t.ram (erAddr R) = 0 ∧ t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ KeepH sp R t
def SH2 (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 4) prg t ∧ t.regs.pc = 0x8ACB ∧ t.ram 1 = 0x41 ∧ t.ram (sk sp 0xFE) = 0x8A ∧
  t.ram (sk sp 0xFD) = 0x5A ∧ t.ram (sk sp 0) = 0xDE ∧ t.ram (sk sp 0xFF) = 0x07 ∧
  t.ram (erAddr R) = 0 ∧ t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ KeepH sp R t
def SH3 (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 4) prg t ∧ t.regs.pc = 0x8B07 ∧ t.ram (sk sp 0xFE) = 0x8A ∧
  t.ram (sk sp 0xFD) = 0x5A ∧ t.ram (sk sp 0) = 0xDE ∧ t.ram (sk sp 0xFF) = 0x07 ∧
  t.ram (erAddr R) = 0 ∧ t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ KeepH sp R t
def SH4 (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame (sp - 2) prg t ∧ t.regs.pc = 0x8A60 ∧ t.ram (sk sp 0) = 0xDE ∧ t.ram (sk sp 0xFF) = 0x07 ∧
  t.ram (erAddr R) = 0 ∧ t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ KeepH sp R t
def SH5 (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xBBFE ∧
  t.ram (erAddr R) = 0 ∧ t.ram 0x753 = 0 ∧ t.ram 0x300 = R 0x300 ∧ KeepH sp R t

/-- Facts about `hcW` and the coin's cell for `bv_decide`. -/
syntax "hc_bv" (ident)? : tactic
set_option hygiene false in
macro_rules
  | `(tactic| hc_bv $h:ident) => `(tactic| (
      simp only [hcW, gocW, writtenY, inMods, digA, sk, inBuf, Bool.or_eq_false_iff, Bool.and_eq_true,
        decide_eq_true_eq] at heb $h:ident ⊢
      bv_decide (config := { enums := false })))
  | `(tactic| hc_bv) => `(tactic| (
      simp only [hcW, gocW, writtenY, inMods, digA, sk, inBuf, Bool.or_eq_false_iff, Bool.and_eq_true,
        decide_eq_true_eq] at heb ⊢
      bv_decide (config := { enums := false })))

/-- The PCs `HandleCoinMetatile` runs through. -/
def hcPcs (a : UInt16) : Bool :=
  gocPcs a || (0xDE05 ≤ a && a ≤ 0xDE22) || (0x8A4D ≤ a && a ≤ 0x8B07)

set_option linter.unusedSectionVars false

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, hcPcs a = true → a ≠ stop) (sp : UInt8) (R prg : UInt16 → UInt8)
  (hhc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
  (hpb : CodeAt prg 0x0A97 pbCode)
  (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
  (hdig : CodeAt prg 0x0F68 digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ sp)
  (hv : R 0x300 ≤ 0xE0) (hcp : R 0x753 = 0) (heb : inBuf (erAddr R) = true)
include hstop hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb

theorem hstepA (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach stop 6 ⟨⟨0xDE05, a, x, y, sp, p⟩, R, prg, cyc, false⟩ (SH1 sp R prg) := by
  intro m
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, h0, h1, hz⟩, hfr⟩ :=
    hcA_base stop (fun a h => hstop a (by revert h; unfold hcPcs gocPcs; bv_decide)) m a x y sp p R prg cyc hhc her
      hI hsp heb
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, h0, h1, hz, ?_, ?_, ?_⟩
  · rw [hfr 0x753 (by hc_bv) (by hc_bv) (by hc_bv)]; exact hcp
  · rw [hfr 0x300 (by hc_bv) (by hc_bv) (by hc_bv)]
  · intro i hn hi
    exact hfr i hn (by hc_bv hi) (by hc_bv hi)

theorem hstepB : ∀ t, SH1 sp R prg t → Reach stop 40 t (SH2 sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, hz, hc, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 hz hc h3 hk ⊢
  subst hb hpr hs hpc
  have e0 : sk (sp - 2) 0 = sk sp 0xFE := by unfold sk; bv_decide
  have eF : sk (sp - 2) 0xFF = sk sp 0xFD := by unfold sk; bv_decide
  have es : sp - 2 - 2 = sp - 4 := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc, h01, h0', h1'⟩, hfr⟩ := b1_base stop
    (fun a h => hstop a (by revert h; unfold hcPcs gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hrc hpb hI
  rw [e0] at h0'; rw [eF] at h1'; rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, h01, h0', h1', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr (sk sp 0) (by hc_bv) (by rw [e0]; hc_bv) (by rw [eF]; hc_bv)]; exact h0
  · rw [hfr (sk sp 0xFF) (by hc_bv) (by rw [e0]; hc_bv) (by rw [eF]; hc_bv)]; exact h1
  · rw [hfr (erAddr R) (by hc_bv) (by rw [e0]; hc_bv) (by rw [eF]; hc_bv)]; exact hz
  · rw [hfr 0x753 (by hc_bv) (by rw [e0]; hc_bv) (by rw [eF]; hc_bv)]; exact hc
  · rw [hfr 0x300 (by hc_bv) (by rw [e0]; hc_bv) (by rw [eF]; hc_bv)]; exact h3
  · intro i hn hi
    rw [hfr i (by hc_bv hi) (by rw [e0]; hc_bv hi) (by rw [eF]; hc_bv hi)]; exact hk i hn hi

theorem hstepC : ∀ t, SH2 sp R prg t → Reach stop 30 t (SH3 sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩
    ⟨⟨hb, hpr, hs, hI⟩, hpc, h01, h2, h3', h0, h1, hz, hc, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h01 h2 h3' h0 h1 hz hc h3 hk ⊢
  subst hb hpr hs hpc
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc⟩, hfr⟩ := b2_base stop
    (fun a h => hstop a (by revert h; unfold hcPcs gocPcs; bv_decide)) m a x y (sp - 4) p ram prg' cyc hpb hI h01
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h2
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h3'
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h0
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h1
  · rw [hfr (erAddr R) (by hc_bv)]; exact hz
  · rw [hfr 0x753 (by decide)]; exact hc
  · rw [hfr 0x300 (by decide)]; exact h3
  · intro i hn hi
    rw [hfr i (by hc_bv hi)]; exact hk i hn hi

theorem hstepD : ∀ t, SH3 sp R prg t → Reach stop 6 t (SH4 sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩
    ⟨⟨hb, hpr, hs, hI⟩, hpc, h2, h3', h0, h1, hz, hc, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h2 h3' h0 h1 hz hc h3 hk ⊢
  subst hb hpr hs hpc
  have e2 : sk (sp - 4) 2 = sk sp 0xFE := by unfold sk; bv_decide
  have e1 : sk (sp - 4) 1 = sk sp 0xFD := by unfold sk; bv_decide
  have es : sp - 4 + 2 = sp - 2 := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc⟩, hfr⟩ := b3_base stop
    (fun a h => hstop a (by revert h; unfold hcPcs gocPcs; bv_decide)) m a x y (sp - 4) p ram prg' cyc hrc hpb hI
    (by rw [e2]; exact h2) (by rw [e1]; exact h3')
  rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h0
  · rw [hfr _ (by unfold sk; bv_decide)]; exact h1
  · rw [hfr (erAddr R) (by hc_bv)]; exact hz
  · rw [hfr 0x753 (by decide)]; exact hc
  · rw [hfr 0x300 (by decide)]; exact h3
  · intro i hn hi
    rw [hfr i (by hc_bv hi)]; exact hk i hn hi

theorem hstepE : ∀ t, SH4 sp R prg t → Reach stop 6 t (SH5 sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, h0, h1, hz, hc, h3, hk⟩ m
  dsimp only at hb hpr hs hI hpc h0 h1 hz hc h3 hk ⊢
  subst hb hpr hs hpc
  have e2 : sk (sp - 2) 2 = sk sp 0 := by unfold sk; bv_decide
  have e1 : sk (sp - 2) 1 = sk sp 0xFF := by unfold sk; bv_decide
  have es : sp - 2 + 2 = sp := by bv_decide
  obtain ⟨j, u, e, ⟨hb, hpr, hs, hI', hpc⟩, hfr⟩ := b4_base stop
    (fun a h => hstop a (by revert h; unfold hcPcs gocPcs; bv_decide)) m a x y (sp - 2) p ram prg' cyc hhc hrc hI
    (by rw [e2]; exact h0) (by rw [e1]; exact h1)
  rw [es] at hs
  refine ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hfr (erAddr R) (by hc_bv)]; exact hz
  · rw [hfr 0x753 (by decide)]; exact hc
  · rw [hfr 0x300 (by decide)]; exact h3
  · intro i hn hi
    rw [hfr i (by hc_bv hi)]; exact hk i hn hi

theorem hstepF : ∀ t, SH5 sp R prg t → Reach stop 480 t (HcPost sp R prg) := by
  rintro ⟨⟨pc, a, x, y, s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, hz, hc, h3, hk⟩
  dsimp only at hb hpr hs hI hpc hz hc h3 hk ⊢
  subst hb hpr hpc
  subst s
  refine (giveOneCoin stop (fun a h => hstop a (by revert h; unfold hcPcs; bv_decide)) sp ram prg' hgoc hout hpro
    hdig hera hsp (by rw [h3]; exact hv) a x y p cyc hI hc).imp ?_
  rintro u ⟨hf, hpc, hku⟩
  refine ⟨hf, hpc, ?_, ?_⟩
  · rw [hku (erAddr R) (by hc_bv)]; exact hz
  · intro i hn hi
    rw [hku i (by hc_bv hi)]; exact hk i hn hi

/-- **`HandleCoinMetatile`** (`$DE05`) runs to `GiveOneCoin`'s `rts` (`$BC48`) with `S` as at entry, not `bad`,
the coin's cell 0, and every byte outside `hcW` unchanged. -/
theorem handleCoin (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach stop 568 ⟨⟨0xDE05, a, x, y, sp, p⟩, R, prg, cyc, false⟩ (HcPost sp R prg) :=
  (((((hstepA stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb a x y p cyc hI).trans
    (hstepB stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb)).trans
    (hstepC stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb)).trans
    (hstepD stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb)).trans
    (hstepE stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb)).trans
    (hstepF stop hstop sp R prg hhc her hrc hpb hgoc hout hpro hdig hera hsp hv hcp heb)

end

/-- `BonusAbs.tCells` (the cells `BonusRoom.tOf` reads: Mario's position, speeds, state, timers), restated here so
this file needs no `BonusAbs` import; `BonusMStep.bonusTCells_eq` identifies them. -/
def bonusTCells : List UInt16 :=
  [0x57, 0x705, 0x700, 0x33, 0x45, 0x1D, 0x783, 0x703, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x708, 0x706, 0x0D,
   0x6D, 0x86, 0x400, 0xB5, 0x490, 0x784]

/-- **After `HandleCoinMetatile`**, Mario's cells (`bonusTCells`) and every block-buffer cell but the coin's are as
they were, and the coin's cell is 0. -/
theorem handleCoin_cells {sp : UInt8} {R prg : UInt16 → UInt8} {t : Plain} (heb : inBuf (erAddr R) = true)
    (h : HcPost sp R prg t) :
    t.ram (erAddr R) = 0 ∧ (∀ a ∈ bonusTCells, t.ram a = R a) ∧
    (∀ i, inBuf i = true → i ≠ erAddr R → t.ram i = R i) := by
  obtain ⟨-, -, hz, hk⟩ := h
  refine ⟨hz, fun a ha => ?_, fun i hi hn => hk i hn ?_⟩
  · simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at ha
    refine hk a ?_ ?_
    · intro he; subst he
      simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq] at heb
      revert heb ha; bv_decide
    · revert ha
      simp only [hcW, gocW, writtenY, inMods, digA, sk, Bool.or_eq_false_iff]
      bv_decide
  · revert hi
    simp only [hcW, gocW, writtenY, inMods, digA, sk, inBuf, Bool.or_eq_false_iff, Bool.and_eq_true,
      decide_eq_true_eq]
    bv_decide

/-! ## The bytes are the ROM's -/

theorem hc_rom : CodeAt FlagTally.rom 0x5E05 hcCode := codeAt_of_matches _ _ _ (by native_decide)
theorem er_rom : CodeAt FlagTally.rom 0x5E1C erCode := codeAt_of_matches _ _ _ (by native_decide)
theorem rc_rom : CodeAt FlagTally.rom 0x0A4D rcCode := codeAt_of_matches _ _ _ (by native_decide)
theorem pb_rom : CodeAt FlagTally.rom 0x0A97 pbCode := codeAt_of_matches _ _ _ (by native_decide)

#print axioms handleCoin
#print axioms handleCoin_cells

end Smb.Routine.BonusHandleCoin
