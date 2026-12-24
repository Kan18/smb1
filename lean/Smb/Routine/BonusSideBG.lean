import Smb.Routine.SideCheck
import Smb.Routine.PipeTrans
import Smb.Routine.BonusGiveCoin

/-!
# The side check of `PlayerBGCollision` with coins and the side pipe

`SideCheck.sideCheck_call` runs `DoPlayerSideCheck` (`$DD5E`) as one symbolic run and excludes a coin or the side
pipe's mouth at any probe that runs. Here the check is in small pieces, none of them excluding anything at the probe
that ends it:

* `sidePro`: `$DD5E`–`$DD65`, the adder offset and the pass counter `$00` = 2.
* `sideLoop`: `SideCheckLoop` (`$DD66`), `iny; sty $eb` and the upper probe's height tests.
* `upperScan_call`: the upper probe and its tests (`SideCheck.upperProbe_call` without the exclusions), to
  `CheckSideMTiles` (`$DD9C`) or `BHalf` (`$DD85`).
* `lowerScan`: `BHalf`, the lower probe, `dec $00` and the next pass or `ExSCH` (`$DD9B`).
* `csmCoin`: `CheckSideMTiles` at a coin, to `HandleCoinMetatile` (`$DE05`).
* `csmToPipe` and `pipeDwnS`: `CheckSideMTiles` at the side pipe's mouth with Mario on the ground facing right, and
  `PipeDwnS` in normal play (engine 8 → 2, the area-change timer), to its `rts` (`$DDFE`).

**`sideScan`** composes the first four (`stepLoop`, `stepUpper`, `stepLower`, by cases on the height and the probes'
metatiles): from `$DD5E` with RAM `R`, the run reaches `ExSCH` if `SideCheck.sideHitProbe prg R = 0`, else
`CheckSideMTiles` with `A` the stopping probe's metatile, `$00` its side (`sideOf`) and `$02`/`$06`/`$07` its cell
(`Fin`). Only scratch bytes change (`SK`).
-/

namespace Smb.Routine.BonusSideBG
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
/-- `upperProbe_call` without its exclusions: an upper probe and its tests, from the JSR at `$DD73` to
`CheckSideMTiles` (`upperHit`, any metatile) or `BHalf` (`$DD85`). -/
theorem upperScan_call (R : UInt16 → UInt8) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD73 ≤ a && a ≤ 0xDD84 || 0xDF9A ≤ a && a ≤ 0xDFB8 || 0xE3B0 ≤ a && a ≤ 0xE431 ||
      0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (hy : y < 0x1C)
    (h86 : ram 0x86 = R 0x86) (hce : ram 0xCE = R 0xCE) (h6d : ram 0x6D = R 0x6D)
    (hbb : ∀ i : UInt16, 0x500 ≤ i → i < 0x800 → ram i = R i) :
    ∃ j p' x' y' c',
      ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD73, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨bif upperHit (bbTile prg R 0 y) then 0xDD9C else 0xDD85, bbTile prg R 0 y, x', y',
        sp, p'⟩, upperRam R y sp prg ram, prg, c', bad⟩).2 ∧ (p' &&& 4 == 0) = false := by
  have hbb' : ∀ i : UInt16, 1280 ≤ i → i < 2048 →
      (bif i == (256 ||| (sp + 255).toUInt16) &&& 2047 then 117
        else bif i == (256 ||| sp.toUInt16) &&& 2047 then 221 else ram i) = R i := by
    intro i h1 h2
    have e1 : (i == (256 ||| (sp + 255).toUInt16) &&& 2047) = false := by bv_decide
    have e2 : (i == (256 ||| sp.toUInt16) &&& 2047) = false := by bv_decide
    rw [e1, e2]; exact hbb i h1 h2
  have hprobe := sideProbe_call R
  revert hprobe; intro hprobe
  have htab : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := htab
  have hrts : prg 0x6431 = 0x60 := by
    have h := hcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  have ht := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD73, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [h1, ht, hrts, hI, probeRam, stackAt] until [56732, 56709] calls [hprobe]
  all_goals
    intros
    clear h1 ht hrts h1code htcode hcode hgcode hprobe hbb'
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    finish_fields [upperRam, probeRam, stackAt, upperHit, climbable, climbExt]

/-- After `BHalf` (`$DD85`): the lower probe at `$EB + 1`, then `CheckSideMTiles` on a nonzero metatile, else
`dec $00` and the next pass or `ExSCH`. -/
def DPost (R : UInt16 → UInt8) (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.y = ram 0xEB + 1 ∧
  ((ram 0xCE < 8 ∨ 0xD0 ≤ ram 0xCE) → t.regs.pc = 0xDD9B ∧ t.ram 0 = ram 0) ∧
  ((8 ≤ ram 0xCE ∧ ram 0xCE < 0xD0) → bbTile prg R 0 (ram 0xEB + 1) ≠ 0 →
    t.regs.pc = 0xDD9C ∧ t.regs.a = bbTile prg R 0 (ram 0xEB + 1) ∧ t.ram 0 = ram 0 ∧
    t.ram 2 = bbRow prg R 0 (ram 0xEB + 1) ∧ t.ram 6 = bbLo prg R 0 (ram 0xEB + 1) ∧ t.ram 7 = 5) ∧
  ((8 ≤ ram 0xCE ∧ ram 0xCE < 0xD0) → bbTile prg R 0 (ram 0xEB + 1) = 0 →
    t.ram 0 = ram 0 - 1 ∧ (ram 0 - 1 ≠ 0 → t.regs.pc = 0xDD66) ∧ (ram 0 - 1 = 0 → t.regs.pc = 0xDD9B)) ∧
  (∀ i : UInt16, i ≠ 0 → (i < 2 || 7 < i) = true → i ≠ stackAt sp 0 → i ≠ stackAt sp 0xFF →
    i ≠ stackAt sp 0xFE → i ≠ stackAt sp 0xFD → i ≠ stackAt sp 0xFC → i ≠ stackAt sp 0xFB → t.ram i = ram i)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
theorem lowerScan (R : UInt16 → UInt8) (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD85 ≤ a && a ≤ 0xDD9C || 0xE3B0 ≤ a && a ≤ 0xE431 ||
      0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode)
    (hcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (hy : ram 0xEB + 1 < 0x1C)
    (h86 : ram 0x86 = R 0x86) (hce : ram 0xCE = R 0xCE) (h6d : ram 0x6D = R 0x6D)
    (hbb : ∀ i : UInt16, 0x500 ≤ i → i < 0x800 → ram i = R i) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD85, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ DPost R sp ram prg t := by
  have hbb' : ∀ i : UInt16, 1280 ≤ i → i < 2048 →
      (bif i == (256 ||| (sp + 255).toUInt16) &&& 2047 then 148
        else bif i == (256 ||| sp.toUInt16) &&& 2047 then 221 else ram i) = R i := by
    intro i h1 h2
    have e1 : (i == (256 ||| (sp + 255).toUInt16) &&& 2047) = false := by bv_decide
    have e2 : (i == (256 ||| sp.toUInt16) &&& 2047) = false := by bv_decide
    rw [e1, e2]; exact hbb i h1 h2
  have hprobe := sideProbe_call R
  revert hprobe; intro hprobe
  have hrts : prg 0x6431 = 0x60 := by
    have h := hcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD85, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [h1, hrts, hI, probeRam, stackAt] until [56731, 56732, 56678] calls [hprobe]
  all_goals
    intros
    clear h1 hrts h1code hcode hgcode hprobe hbb'
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [DPost, stackAt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h0 hi s0 s1 s2 s3 s4 s5 => ?_⟩
    all_goals
      (try simp only [probeRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
        bbYPos, bbPage, stackAt] at *)
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- `$DD5E`–`$DD65`: `ldy $eb; iny; iny; lda #2; sta $00`. -/
def P0Post (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDD66 ∧
  t.regs.y = ram 0xEB + 2 ∧ t.ram 0 = 2 ∧ (∀ i : UInt16, i ≠ 0 → t.ram i = ram i)

set_option maxHeartbeats 8000000 in
theorem sidePro (stop : UInt16) (hstop : ∀ a : UInt16, (0xDD5E ≤ a && a ≤ 0xDD66) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xDD5E, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ P0Post sp ram prg t := by
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 6)).run ⟨⟨0xDD5E, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [h1, hI] until 56678
  all_goals
    intros
    clear h1 h1code
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [P0Post]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
    all_goals
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- `SideCheckLoop` (`$DD66`): `iny; sty $eb`, then the height tests for the upper probe. -/
def U0Post (sp y : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.y = y + 1 ∧
  t.ram 0xEB = y + 1 ∧ (∀ i : UInt16, i ≠ 0xEB → t.ram i = ram i) ∧
  (ram 0xCE < 0x20 → t.regs.pc = 0xDD85) ∧ (0xE4 ≤ ram 0xCE → t.regs.pc = 0xDD9B) ∧
  ((0x20 ≤ ram 0xCE ∧ ram 0xCE < 0xE4) → t.regs.pc = 0xDD73)

set_option maxHeartbeats 8000000 in
theorem sideLoop (stop : UInt16) (hstop : ∀ a : UInt16, (0xDD66 ≤ a && a ≤ 0xDD73 || a == 0xDD85 || a == 0xDD9B) = true →
      a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 8)).run ⟨⟨0xDD66, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ U0Post sp y ram prg t := by
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 8)).run ⟨⟨0xDD66, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [h1, hI] until [56691, 56709, 56731]
  all_goals
    intros
    clear h1 h1code
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [U0Post]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_, ?_⟩
    all_goals
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- `CheckSideMTiles` (`$DD9C`) at a coin: to `HandleCoinMetatile` (`$DE05`). Writes the return addresses and the
coin sound (`$FE`). -/
def CoinPost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDE05 ∧
  (∀ i : UInt16, i ≠ 0xFE → i ≠ stackAt sp 0 → i ≠ stackAt sp 0xFF → i ≠ stackAt sp 0xFE → i ≠ stackAt sp 0xFD →
    t.ram i = ram i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem csmCoin (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD9C ≤ a && a ≤ 0xDDAE || a == 0xDE05 || 0xDEBD ≤ a && a ≤ 0xDEC3 ||
      0xDF8B ≤ a && a ≤ 0xDFB8) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (h3code : CodeAt prg 0x5EBD chkInvisibleCode)
    (htcode : CodeAt prg 0x5F8B tileClassCode) (hI : (p &&& 4 == 0) = false) (hc : a = 0xC2 ∨ a = 0xC3) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xDD9C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ CoinPost sp ram prg t := by
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  have h3 := h3code; simp only [CodeAt, chkInvisibleCode, UInt16.reduceAdd] at h3
  have ht := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht
  have htab : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := htab
  rcases hc with rfl | rfl
  all_goals
    generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 40)).run ⟨⟨0xDD9C, _, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
    sym_run hrun [h1, h3, ht, ht0, ht1, ht2, ht3, hI] until 56837
    all_goals
      intros
      clear h1 h3 ht h1code h3code htcode
      subst hrun
      (try simp only [bne] at *)
      call_fuel
      refine ⟨_, rfl, ?_⟩
      simp only [CoinPost, stackAt]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun i h0 s0 s1 s2 s3 => ?_⟩
      all_goals
        (try sym_exec [bne])
        try (fun_congr; bv_decide (config := { enums := false }))

/-- `CheckSideMTiles` at the side pipe's mouth with Mario on the ground facing right: to `PipeDwnS` (`$DDCE`). -/
def ToPipePost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDDCE ∧
  (∀ i : UInt16, i ≠ stackAt sp 0 → i ≠ stackAt sp 0xFF → i ≠ stackAt sp 0xFE → i ≠ stackAt sp 0xFD →
    t.ram i = ram i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem csmToPipe (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD9C ≤ a && a ≤ 0xDDCE || 0xDEBD ≤ a && a ≤ 0xDEC3 || 0xDEDD ≤ a && a ≤ 0xDEE7 ||
      0xDF8B ≤ a && a ≤ 0xDFB8) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (h3code : CodeAt prg 0x5EBD chkInvisibleCode)
    (h4code : CodeAt prg 0x5EDD chkJumpspringCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hI : (p &&& 4 == 0) = false)
    (hpipe : a = 0x6C ∨ a = 0x1F) (hst : ram 0x1D = 0) (hface : ram 0x33 = 1) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xDD9C, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ ToPipePost sp ram prg t := by
  have h1 := h1code; simp only [CodeAt, sideCheckCode, UInt16.reduceAdd] at h1
  have h3 := h3code; simp only [CodeAt, chkInvisibleCode, UInt16.reduceAdd] at h3
  have h4 := h4code; simp only [CodeAt, chkJumpspringCode, UInt16.reduceAdd] at h4
  have ht := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht
  have htab : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  obtain ⟨ht0, ht1, ht2, ht3⟩ := htab
  rcases hpipe with rfl | rfl
  all_goals
    generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xDD9C, _, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
    sym_run hrun [h1, h3, h4, ht, ht0, ht1, ht2, ht3, hI, hst, hface] until 56782
    all_goals
      intros
      clear h1 h3 h4 ht h1code h3code h4code htcode
      subst hrun
      (try simp only [bne] at *)
      call_fuel
      refine ⟨_, rfl, ?_⟩
      simp only [ToPipePost, stackAt]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun i s0 s1 s2 s3 => ?_⟩
      all_goals
        (try sym_exec [bne])
        try (fun_congr; bv_decide (config := { enums := false }))

/-- `PipeDwnS` (`$DDCE`) in normal play, to its `rts` (`$DDFE`): the engine routine 2 and the area-change timer. -/
def PipePost (ram prg : UInt16 → UInt8) (sp : UInt8) (t : Plain) : Prop :=
  t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDDFE ∧
  t.ram 0x0E = 2 ∧ t.ram 0x6DE = PipeTrans.sideTimer ram ∧
  (∀ i : UInt16, i ≠ 0x0E → i ≠ 0x6DE → i ≠ 0x3C4 → i ≠ 0xFF → t.ram i = ram i)

set_option maxHeartbeats 8000000 in
theorem pipeDwnS (stop : UInt16) (hstop : ∀ a : UInt16, (0xDDCE ≤ a && a ≤ 0xDDFE) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hscode : CodeAt prg 0x5DCE PipeTrans.sideCode) (hI : (p &&& 4 == 0) = false) (h8 : ram 0x0E = 8) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDDCE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ PipePost ram prg sp t := by
  have hs := hscode; simp only [CodeAt, PipeTrans.sideCode, UInt16.reduceAdd] at hs
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDDCE, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hs, hI, h8] until 56830
  all_goals
    intros
    clear hs hscode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    simp only [PipePost, PipeTrans.sideTimer]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i h0 h1 h2 h3 => ?_⟩
    all_goals
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-! ## The whole scan -/

theorem Reach.of {stop : UInt16} {K : Nat} {s : Plain} {P : Plain → Prop} (h : P s) : Reach stop K s P :=
  fun m => ⟨K, s, by rw [Nat.add_comm], h⟩

/-- The side check's writes are scratch: the RAM keeps the reference RAM `R` elsewhere. -/
def SK (sp : UInt8) (R : UInt16 → UInt8) (t : Plain) : Prop := ∀ i, sideScratch sp i = false → t.ram i = R i

/-- `sideHitProbe` from its inputs. -/
def shpF (h : UInt8) (u3 : Bool) (t4 : UInt8) (u5 : Bool) (t6 : UInt8) : UInt8 :=
  bif decide (0xE4 ≤ h) then 0
  else bif decide (0x20 ≤ h) && u3 then 3
  else bif decide (h < 8) || decide (0xD0 ≤ h) then 0
  else bif t4 != 0 then 4
  else bif decide (0x20 ≤ h) && u5 then 5
  else bif t6 != 0 then 6
  else 0

theorem shp_def (prg R : UInt16 → UInt8) : sideHitProbe prg R =
    shpF (R 0xCE) (upperHit (sideTile prg R 3)) (sideTile prg R 4) (upperHit (sideTile prg R 5)) (sideTile prg R 6) :=
  rfl

/-- How the side check ends: `ExSCH` if no probe stopped it, else `CheckSideMTiles` at the stopping probe's metatile,
with `$00` its side and `$02`, `$06`, `$07` its cell. -/
def Fin (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ SK sp R t ∧ (sideHitProbe prg R = 0 → t.regs.pc = 0xDD9B) ∧
  (sideHitProbe prg R ≠ 0 → t.regs.pc = 0xDD9C ∧ t.regs.a = sideTile prg R (sideHitProbe prg R) ∧
    t.ram 0 = sideOf prg R ∧ t.ram 2 = bbRow prg R 0 (R 0xEB + sideHitProbe prg R) ∧
    t.ram 6 = bbLo prg R 0 (R 0xEB + sideHitProbe prg R) ∧ t.ram 7 = 5)

theorem upperRam_sk {R : UInt16 → UInt8} {y sp : UInt8} {prg ram : UInt16 → UInt8} (i : UInt16)
    (h : sideScratch sp i = false) : upperRam R y sp prg ram i = ram i := by
  revert h
  simp only [sideScratch, upperRam, probeRam, stackAt]
  generalize bbRow prg R 0 y = r0
  generalize bbTile prg R 0 y = r1
  generalize bbNybble R 1 0 = r2
  generalize bbXSum prg R 0 y = r3
  generalize bbLo prg R 0 y = r4
  generalize bbColumn prg R 0 y = r5
  generalize ram i = v
  bv_decide

theorem upperRam_cells {R : UInt16 → UInt8} {y sp : UInt8} {prg ram : UInt16 → UInt8} :
    upperRam R y sp prg ram 2 = bbRow prg R 0 y ∧ upperRam R y sp prg ram 6 = bbLo prg R 0 y ∧
    upperRam R y sp prg ram 7 = 5 ∧ upperRam R y sp prg ram 0 = ram 0 ∧
    upperRam R y sp prg ram 0xEB = ram 0xEB := by
  simp only [upperRam, probeRam, stackAt]
  generalize bbRow prg R 0 y = r0
  generalize bbTile prg R 0 y = r1
  generalize bbNybble R 1 0 = r2
  generalize bbXSum prg R 0 y = r3
  generalize bbLo prg R 0 y = r4
  generalize bbColumn prg R 0 y = r5
  generalize ram 0 = v
  generalize ram 0xEB = w
  bv_decide

theorem sk_agree {sp : UInt8} {R : UInt16 → UInt8} {t : Plain} (h : SK sp R t) :
    t.ram 0x86 = R 0x86 ∧ t.ram 0xCE = R 0xCE ∧ t.ram 0x6D = R 0x6D ∧
    ∀ i : UInt16, 0x500 ≤ i → i < 0x800 → t.ram i = R i := by
  refine ⟨h _ ?_, h _ ?_, h _ ?_, fun i h1 h2 => h i ?_⟩
  all_goals
    simp only [sideScratch, stackAt]
    (try revert h1 h2)
    bv_decide

/-- The PCs of the side check up to `CheckSideMTiles`. -/
def scanPcs (a : UInt16) : Bool :=
  (0xDD5E ≤ a && a ≤ 0xDD9C) || (0xDF8B ≤ a && a ≤ 0xDFB8) || (0xE3B0 ≤ a && a ≤ 0xE431) ||
  (0x9BDD ≤ a && a ≤ 0x9BF5)

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (sp : UInt8) (R prg : UInt16 → UInt8)
  (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (heb : R 0xEB < 0x16)
include hstop h1code htcode hbcode hgcode heb

def Lp (y c : UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xDD66 ∧ t.regs.y = y ∧ t.ram 0 = c ∧ SK sp R t
def U1p (y c : UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xDD73 ∧ t.regs.y = y ∧ t.ram 0xEB = y ∧ t.ram 0 = c ∧ SK sp R t
def BHp (y c : UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xDD85 ∧ t.ram 0xEB = y ∧ t.ram 0 = c ∧ SK sp R t

omit hstop h1code htcode hbcode hgcode heb in
/-- The run from the loop head: `sideLoop`. -/
theorem stepLoop (hst : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (h1code : CodeAt prg 0x5D5E sideCheckCode)
    (y c : UInt8) : ∀ t, Lp sp R prg y c t →
    Reach stop 8 t (fun u => (Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9B ∧ 0xE4 ≤ R 0xCE) ∨
      (BHp sp R prg (y + 1) c u ∧ R 0xCE < 0x20) ∨
      (U1p sp R prg (y + 1) c u ∧ 0x20 ≤ R 0xCE ∧ R 0xCE < 0xE4)) := by
  rintro ⟨⟨pc, a, x, y', s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, hy, h0, hk⟩ m
  dsimp only at hb hpr hs hI hpc hy h0 hk ⊢
  subst hb hpc y'
  subst prg' s
  obtain ⟨j, u, e, hb, hpr, hs, hI', hy, heb', hfr, hp1, hp2, hp3⟩ := sideLoop stop
    (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y sp p ram prg cyc h1code hI
  have hce : ram 0xCE = R 0xCE := (sk_agree hk).2.1
  have hk' : SK sp R u := fun i hi => by
    rw [hfr i (by intro he; subst he; simp [sideScratch] at hi)]; exact hk i hi
  have h0' : u.ram 0 = c := by rw [hfr 0 (by decide)]; exact h0
  refine ⟨j, u, e, ?_⟩
  rw [hce] at hp1 hp2 hp3
  by_cases c1 : R 0xCE < 0x20
  · exact Or.inr (Or.inl ⟨⟨⟨hb, hpr, hs, hI'⟩, hp1 c1, heb', h0', hk'⟩, c1⟩)
  · by_cases c2 : 0xE4 ≤ R 0xCE
    · exact Or.inl ⟨⟨hb, hpr, hs, hI'⟩, hk', hp2 c2, c2⟩
    · have c1' : 0x20 ≤ R 0xCE := by revert c1; bv_decide
      have c2' : R 0xCE < 0xE4 := by revert c2; bv_decide
      exact Or.inr (Or.inr ⟨⟨⟨hb, hpr, hs, hI'⟩, hp3 ⟨c1', c2'⟩, hy, heb', h0', hk'⟩, c1', c2'⟩)

end

/-- Where a probe that stops the check leaves `CheckSideMTiles`. -/
def HitAt (sp : UInt8) (R prg : UInt16 → UInt8) (y c : UInt8) (u : Plain) : Prop :=
  Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9C ∧ u.regs.a = bbTile prg R 0 y ∧ u.ram 0 = c ∧
  u.ram 2 = bbRow prg R 0 y ∧ u.ram 6 = bbLo prg R 0 y ∧ u.ram 7 = 5

theorem stepUpper (stop : UInt16) (hst : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (sp : UInt8)
    (R prg : UInt16 → UInt8) (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (y c : UInt8) (hy : y < 0x1C) : ∀ t, U1p sp R prg y c t →
    Reach stop 100 t (fun u => (HitAt sp R prg y c u ∧ upperHit (bbTile prg R 0 y) = true) ∨
      (BHp sp R prg y c u ∧ upperHit (bbTile prg R 0 y) = false)) := by
  rintro ⟨⟨pc, a, x, y', s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, hy', heb', h0, hk⟩ m
  dsimp only at hb hpr hs hI hpc hy' heb' h0 hk ⊢
  subst hb hpc
  subst prg' s y'
  obtain ⟨h86, hce, h6d, hbb⟩ := sk_agree hk
  obtain ⟨j, p', x', y'', c', e, hI'⟩ := upperScan_call R stop
    (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y sp p ram prg cyc false h1code htcode hbcode
    hgcode hI hy h86 hce h6d hbb
  obtain ⟨c2, c6, c7, c0, cEB⟩ := upperRam_cells (R := R) (y := y) (sp := sp) (prg := prg) (ram := ram)
  have hk' : ∀ i, sideScratch sp i = false → upperRam R y sp prg ram i = R i := fun i hi => by
    rw [upperRam_sk i hi]; exact hk i hi
  refine ⟨j, _, e, ?_⟩
  cases hu : upperHit (bbTile prg R 0 y)
  · exact Or.inr ⟨⟨⟨rfl, rfl, rfl, hI'⟩, by simp [hu], cEB.trans heb', c0.trans h0, hk'⟩, rfl⟩
  · exact Or.inl ⟨⟨⟨rfl, rfl, rfl, hI'⟩, hk', by simp [hu], rfl, c0.trans h0, c2, c6, c7⟩, rfl⟩

theorem stepLower (stop : UInt16) (hst : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (sp : UInt8)
    (R prg : UInt16 → UInt8) (h1code : CodeAt prg 0x5D5E sideCheckCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (y c : UInt8) (hy : y + 1 < 0x1C) : ∀ t, BHp sp R prg y c t →
    Reach stop 100 t (fun u => (Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9B ∧ (R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE)) ∨
      (HitAt sp R prg (y + 1) c u ∧ 8 ≤ R 0xCE ∧ R 0xCE < 0xD0 ∧ bbTile prg R 0 (y + 1) ≠ 0) ∨
      (8 ≤ R 0xCE ∧ R 0xCE < 0xD0 ∧ bbTile prg R 0 (y + 1) = 0 ∧ (c - 1 ≠ 0 → Lp sp R prg (y + 1) (c - 1) u) ∧
        (c - 1 = 0 → Frame sp prg u ∧ SK sp R u ∧ u.regs.pc = 0xDD9B))) := by
  rintro ⟨⟨pc, a, x, y', s, p⟩, ram, prg', cyc, bad⟩ ⟨⟨hb, hpr, hs, hI⟩, hpc, heb', h0, hk⟩ m
  dsimp only at hb hpr hs hI hpc heb' h0 hk ⊢
  subst hb hpc
  subst prg' s
  obtain ⟨h86, hce, h6d, hbb⟩ := sk_agree hk
  dsimp only at h86 hce h6d hbb
  obtain ⟨j, u, e, hb, hpr, hs, hI', hyu, hx, hhit, hzero, hfr⟩ := lowerScan R stop
    (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y' sp p ram prg cyc h1code hbcode hgcode hI
    (by rw [heb']; exact hy) h86 hce h6d hbb
  rw [heb'] at hyu hhit hzero
  rw [hce, h0] at hx hhit hzero
  have hk' : SK sp R u := fun i hi => by
    simp only [sideScratch, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0', h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, s0⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩ := hi
    rw [hfr i h0' (by revert h2 h3 h4 h5 h6 h7; bv_decide) s0 s1 s2 s3 s4 s5]
    exact hk i (by simp [sideScratch, *])
  refine ⟨j, u, e, ?_⟩
  by_cases c1 : R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE
  · exact Or.inl ⟨⟨hb, hpr, hs, hI'⟩, hk', (hx c1).1, c1⟩
  · have c1' : 8 ≤ R 0xCE ∧ R 0xCE < 0xD0 := by
      constructor <;> (revert c1; simp only [not_or]; intro ⟨a1, a2⟩; revert a1 a2; bv_decide)
    by_cases ct : bbTile prg R 0 (y + 1) = 0
    · obtain ⟨hz0, hn, hz⟩ := hzero c1' ct
      refine Or.inr (Or.inr ⟨c1'.1, c1'.2, ct, fun hc => ⟨⟨hb, hpr, hs, hI'⟩, hn hc, hyu, hz0, hk'⟩,
        fun hc => ⟨⟨hb, hpr, hs, hI'⟩, hk', hz hc⟩⟩)
    · obtain ⟨hpc, ha, hz0, c2, c6, c7⟩ := hhit c1' ct
      exact Or.inr (Or.inl ⟨⟨⟨hb, hpr, hs, hI'⟩, hk', hpc, ha, hz0, c2, c6, c7⟩, c1'.1, c1'.2, ct⟩)

theorem Reach.pad {stop : UInt16} {K1 K2 : Nat} {s : Plain} {P : Plain → Prop} (h : Reach stop K2 s P) :
    Reach stop (K1 + K2) s P := fun m => reach_mono (by omega) h m

theorem fin_exit {sp : UInt8} {R prg : UInt16 → UInt8} {u : Plain} (hf : Frame sp prg u) (hk : SK sp R u)
    (hpc : u.regs.pc = 0xDD9B) (hs : sideHitProbe prg R = 0) : Fin sp R prg u :=
  ⟨hf, hk, fun _ => hpc, fun h => absurd hs h⟩

theorem fin_hit {sp : UInt8} {R prg : UInt16 → UInt8} {u : Plain} (k c : UInt8)
    (h : HitAt sp R prg (R 0xEB + k) c u) (hs : sideHitProbe prg R = k) (hk : k ≠ 0)
    (hc : sideOf prg R = c) : Fin sp R prg u := by
  obtain ⟨hf, hsk, hpc, ha, h0, h2, h6, h7⟩ := h
  refine ⟨hf, hsk, fun h => absurd (hs.symm.trans h) hk, fun _ => ?_⟩
  rw [hs, hc]
  exact ⟨hpc, ha, h0, h2, h6, h7⟩

/-- `sideHitProbe` and `sideOf` from the facts a path establishes. -/
macro "shp_tac" : tactic => `(tactic| (
  simp only [sideOf, shp_def, shpF, sideTile, bne] at *
  bv_decide (config := { enums := false })))

theorem sideScan (stop : UInt16) (hst : ∀ a : UInt16, scanPcs a = true → a ≠ stop) (sp : UInt8)
    (R prg : UInt16 → UInt8) (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (heb : R 0xEB < 0x16) (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach stop (6 + (8 + (100 + (100 + (8 + (100 + 100)))))) ⟨⟨0xDD5E, a, x, y, sp, p⟩, R, prg, cyc, false⟩
      (Fin sp R prg) := by
  have e3 : R 0xEB + 2 + 1 = R 0xEB + 3 := by bv_decide
  have e4 : R 0xEB + 3 + 1 = R 0xEB + 4 := by bv_decide
  have e5 : R 0xEB + 4 + 1 = R 0xEB + 5 := by bv_decide
  have e6 : R 0xEB + 5 + 1 = R 0xEB + 6 := by bv_decide
  have y3 : R 0xEB + 3 < 0x1C := by revert heb; bv_decide
  have y4 : R 0xEB + 3 + 1 < 0x1C := by revert heb; bv_decide
  have y5 : R 0xEB + 5 < 0x1C := by revert heb; bv_decide
  have y6 : R 0xEB + 5 + 1 < 0x1C := by revert heb; bv_decide
  have c21 : (2 : UInt8) - 1 ≠ 0 := by decide
  have c11 : (1 : UInt8) - 1 = 0 := by decide
  have L := stepLoop stop sp R prg hst h1code
  have U := stepUpper stop hst sp R prg h1code htcode hbcode hgcode
  have D := stepLower stop hst sp R prg h1code hbcode hgcode
  -- the prologue
  refine Reach.trans (P := Lp sp R prg (R 0xEB + 2) 2) (fun m => ?_) ?_
  · obtain ⟨j, u, e, hb, hpr, hs, hI', hpc, hy, h0, hfr⟩ := sidePro stop
      (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y sp p R prg cyc h1code hI
    exact ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, hy, h0, fun i hi => hfr i (by
      intro he; subst he; simp [sideScratch] at hi)⟩
  intro t hL
  refine Reach.trans (L _ _ t hL) ?_
  rintro t (⟨hf, hk, hpc, hE4⟩ | ⟨hB, hlt⟩ | ⟨hU, hge, hlt⟩)
  · exact Reach.of (fin_exit hf hk hpc (by shp_tac))
  · -- below `$20`: no upper probes
    rw [e3] at hB
    refine Reach.pad (Reach.trans (D _ _ y4 t hB) ?_)
    rintro t (⟨hf, hk, hpc, hc⟩ | ⟨hH, h8, hD0, ht⟩ | ⟨h8, hD0, ht, hn, -⟩)
    · exact Reach.of (fin_exit hf hk hpc (by shp_tac))
    · rw [e4] at hH ht
      exact Reach.of (fin_hit 4 2 hH (by shp_tac) (by decide) (by shp_tac))
    · rw [e4] at ht hn
      refine Reach.trans (L _ _ t (hn c21)) ?_
      rintro t (⟨hf, hk, hpc, hE4⟩ | ⟨hB, -⟩ | ⟨-, hge, -⟩)
      · exact absurd hE4 (by revert hlt; bv_decide)
      · rw [e5] at hB
        refine Reach.pad ((D _ _ y6 t hB).imp ?_)
        rintro t (⟨hf, hk, hpc, hc⟩ | ⟨hH, -, -, ht6⟩ | ⟨-, -, ht6, -, hz⟩)
        · exact fin_exit hf hk hpc (by shp_tac)
        · rw [e6] at hH ht6
          exact fin_hit 6 1 hH (by shp_tac) (by decide) (by shp_tac)
        · rw [e6] at ht6
          obtain ⟨hf, hk, hpc⟩ := hz c11
          exact fin_exit hf hk hpc (by shp_tac)
      · exact absurd hge (by revert hlt; bv_decide)
  · -- the upper probe runs
    rw [e3] at hU
    refine Reach.trans (U _ _ y3 t hU) ?_
    rintro t (⟨hH, hu⟩ | ⟨hB, hu⟩)
    · exact Reach.of (fin_hit 3 2 hH (by shp_tac) (by decide) (by shp_tac))
    refine Reach.trans (D _ _ y4 t hB) ?_
    rintro t (⟨hf, hk, hpc, hc⟩ | ⟨hH, h8, hD0, ht⟩ | ⟨h8, hD0, ht, hn, -⟩)
    · exact Reach.of (fin_exit hf hk hpc (by shp_tac))
    · rw [e4] at hH ht
      exact Reach.of (fin_hit 4 2 hH (by shp_tac) (by decide) (by shp_tac))
    · rw [e4] at ht hn
      refine Reach.trans (L _ _ t (hn c21)) ?_
      rintro t (⟨hf, hk, hpc, hE4⟩ | ⟨-, hlt'⟩ | ⟨hU, -, -⟩)
      · exact absurd hE4 (by revert hD0; bv_decide)
      · exact absurd hlt' (by revert hge; bv_decide)
      · rw [e5] at hU
        refine Reach.trans (U _ _ y5 t hU) ?_
        rintro t (⟨hH, hu5⟩ | ⟨hB, hu5⟩)
        · exact Reach.of (fin_hit 5 1 hH (by shp_tac) (by decide) (by shp_tac))
        refine (D _ _ y6 t hB).imp ?_
        rintro t (⟨hf, hk, hpc, hc⟩ | ⟨hH, -, -, ht6⟩ | ⟨-, -, ht6, -, hz⟩)
        · exact fin_exit hf hk hpc (by shp_tac)
        · rw [e6] at hH ht6
          exact fin_hit 6 1 hH (by shp_tac) (by decide) (by shp_tac)
        · rw [e6] at ht6
          obtain ⟨hf, hk, hpc⟩ := hz c11
          exact fin_exit hf hk hpc (by shp_tac)

end Smb.Routine.BonusSideBG
