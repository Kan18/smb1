import Smb.Model.Game.BonusFootHead

/-! Adapted from old BonusL2Caller, BonusBG, BonusL2FootCoin and BonusL1FootPre. Only the small-player pickup paths are imported. -/
namespace Smb.Model.Game.BonusFoot
open Smb Smb.Routine Smb.Symbolic Smb.Movement Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
def CallerAt (sp : UInt8) (r out : UInt16 → UInt8) (engine : Bool := false) : Prop := sp = 0xF5 → CallerKept r out engine

theorem CallerAt.trans {engine : Bool} {sp : UInt8} {r s t : UInt16 → UInt8} (a : CallerAt sp r s engine) (b : CallerAt sp s t engine) :
    CallerAt sp r t engine := fun e i h => (b e i h).trans (a e i h)

theorem CallerAt.restrict {sp : UInt8} {r u : UInt16 → UInt8} {eng : Bool} (h : CallerAt sp r u eng)
    (keep : Bool) : CallerAt sp r u (eng && keep) := by
  intro e i hi
  apply h e i
  simp only [callerByte] at hi ⊢
  bv_decide

theorem CallerAt.without {sp : UInt8} {r u : UInt16 → UInt8} {eng : Bool} (h : CallerAt sp r u eng) :
    CallerAt sp r u := by simpa using h.restrict false
def footK (prg ram : UInt16 → UInt8) : UInt8 :=
  bif coinTile (bbTile prg ram 0 (ram 0xEB + 1)) then ram 0xEB + 1 else ram 0xEB + 2

/-- `DoFootCheck` finds a coin, from its own RAM. -/
def footCoinHere (prg ram : UInt16 → UInt8) : Bool :=
  ram 0xCE < 0xCF && (coinTile (bbTile prg ram 0 (ram 0xEB + 1)) ||
    bbTile prg ram 0 (ram 0xEB + 1) == 0 && coinTile (bbTile prg ram 0 (ram 0xEB + 2)))

def FootCoinPost (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDD1A ∧
    t.ram 2 = bbRow prg ram 0 (footK prg ram) ∧ t.ram 6 = bbLo prg ram 0 (footK prg ram) ∧ t.ram 7 = 5) ∧
  (∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → t.ram i = ram i)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 20000 in
/-- **`DoFootCheck` (`$DCF6`) to `AwardTouchedCoin`** when a foot finds a coin. -/
theorem footCoin_base_saved (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDCF6 ≤ a && a ≤ 0xDD1A || 0xDF8B ≤ a && a ≤ 0xDFB8 || 0xE3B0 ≤ a && a ≤ 0xE431 ||
      0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (heb : ram 0xEB < 0x10) (hc : footCoinHere prg ram = true) (eng : Bool := false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xDCF6, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FootCoinPost sp ram prg t ∧ CallerAt sp ram t.ram eng := by
  have hrtsb : prg 0x6431 = 0x60 := by
    have h := hbcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have hf2 := hfcode
  simp only [CodeAt, doFootCheckCode, UInt16.reduceAdd] at hf2
  have ht2 := htcode
  simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht2
  replace hf2 := fun (_ : Unit) => hf2
  replace ht2 := fun (_ : Unit) => ht2
  simp only [footCoinHere, coinTile, bne] at hc
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 200)).run ⟨⟨0xDCF6, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hf2 (), ht2 (), hrtsb, hI, hc, bbFlags, bbYAdd, bbRam, bbNybble, bbXPos, bbYPos, bbPage,
      bbTile_wr, bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs,
      bbColumn_wrs] until [56602, 56605, 56670]
    calls [bbFeet_call]
  all_goals
    intros
    clear hf2 ht2 hfcode htcode hbcode hbacode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    refine ⟨_, rfl, ?_⟩
    subst_vars
    simp only [FootCoinPost, footK, coinTile]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 => ?_⟩, fun eq i hi => ?_⟩
    all_goals try (subst sp; simp only [callerByte] at hi)
    all_goals
      (try simp only [bne, bbRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
        bbYPos, bbPage, bbFlags] at *)
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

/-- `DoFootCheck` finds a coin (as `BonusBGRom.footCoinHere`). -/
def fCoin (prg R : UInt16 → UInt8) : Bool :=
  R 0xCE < 0xCF && (coinTile (bbTile prg R 0 (R 0xEB + 1)) ||
    bbTile prg R 0 (R 0xEB + 1) == 0 && coinTile (bbTile prg R 0 (R 0xEB + 2)))

/-- After the left foot's probe. -/
def FAPost (sp : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧ t.regs.pc = 0xDD06 ∧
    t.regs.a = bbTile prg R 0 (R 0xEB + 1) ∧ t.regs.y = R 0xEB + 1) ∧
  (∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → t.ram i = R i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem footA_saved (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDCF6 ≤ a && a ≤ 0xDD06 || 0xDF8B ≤ a && a ≤ 0xDFB8 ||
      0xE3B0 ≤ a && a ≤ 0xE431 || 0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (R prg : UInt16 → UInt8) (cyc : UInt64)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (heb : R 0xEB < 0x10) (hcf : R 0xCE < 0xCF)
    (hc : coinTile (bbTile prg R 0 (R 0xEB + 1)) = false) (eng : Bool := false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDCF6, a, x, y, sp, p⟩, R, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FAPost sp R prg t ∧ CallerAt sp R t.ram eng := by
  have hrtsb : prg 0x6431 = 0x60 := by
    have h := hbcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have hf2 := hfcode
  simp only [CodeAt, doFootCheckCode, UInt16.reduceAdd] at hf2
  have ht2 := htcode
  simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht2
  replace hf2 := fun (_ : Unit) => hf2
  replace ht2 := fun (_ : Unit) => ht2
  simp only [coinTile, bne] at hc
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDCF6, a, x, y, sp, p⟩, R, prg, cyc, false⟩).2 = f
  sym_run hrun [hf2 (), ht2 (), hrtsb, hI, hcf, bbFlags, bbYAdd, bbRam, bbNybble, bbXPos, bbYPos, bbPage,
      bbTile_wr, bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs,
      bbColumn_wrs] until [56602, 56582]
    calls [bbFeet_call]
  all_goals
    intros
    clear hf2 ht2 hfcode htcode hbcode hbacode
    subst hrun
    (try simp only [bne] at *)
    first
    | (exfalso
       simp only [bne, bbRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
          bbYPos, bbPage, bbFlags] at *
       bv_decide (config := { enums := false }))
    | skip
    call_fuel
    refine ⟨_, rfl, ?_⟩
    subst_vars
    simp only [FAPost]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i h1 h2 h3 => ?_⟩, fun eq i hi => ?_⟩
    all_goals try (subst sp; simp only [callerByte] at hi)
    all_goals
      (try simp only [bne, bbRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
        bbYPos, bbPage, bbFlags] at *)
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

theorem footA (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDCF6 ≤ a && a ≤ 0xDD06 || 0xDF8B ≤ a && a ≤ 0xDFB8 ||
      0xE3B0 ≤ a && a ≤ 0xE431 || 0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (R prg : UInt16 → UInt8) (cyc : UInt64)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (heb : R 0xEB < 0x10) (hcf : R 0xCE < 0xCF)
    (hc : coinTile (bbTile prg R 0 (R 0xEB + 1)) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDCF6, a, x, y, sp, p⟩, R, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FAPost sp R prg t := by
  obtain ⟨j,t,run,out,_⟩ := footA_saved stop hstop m a x y sp p R prg cyc hfcode htcode hbcode hbacode hI heb hcf hc
  exact ⟨j,t,run,out⟩

/-- After the right foot's probe, from `$DD06` with the left foot's metatile `l` and `Y = k`. -/
def FBPost (sp l k : UInt8) (R prg : UInt16 → UInt8) (t : Plain) : Prop :=
  (t.bad = false ∧ t.prg = prg ∧ t.regs.s = sp ∧ (t.regs.p &&& 4 == 0) = false ∧
    t.regs.pc = (bif l != 0 || bbTile prg R 0 (k + 1) != 0 then 0xDD1D else 0xDD5E) ∧
    ((l != 0 || bbTile prg R 0 (k + 1) != 0) = true →
      t.regs.a = (bif l == 0 then bbTile prg R 0 (k + 1) else l))) ∧
  t.ram 0 = bbTile prg R 0 (k + 1) ∧ t.ram 1 = l ∧ t.ram 4 = R 0xCE &&& 0x0F ∧
  (∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → t.ram i = R i)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem footB_saved (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD06 ≤ a && a ≤ 0xDD1D || a == 0xDD5E || 0xDF8B ≤ a && a ≤ 0xDFB8 ||
      0xE3B0 ≤ a && a ≤ 0xE431 || 0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (l x k sp p : UInt8) (R prg : UInt16 → UInt8) (cyc : UInt64)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (hk : k < 0x11)
    (hc : (l == 0 && coinTile (bbTile prg R 0 (k + 1))) = false) (eng : Bool := false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD06, l, x, k, sp, p⟩, R, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FBPost sp l k R prg t ∧ CallerAt sp R t.ram eng := by
  have hrtsb : prg 0x6431 = 0x60 := by
    have h := hbcode; simp only [CodeAt, blockBufferCode, UInt16.reduceAdd] at h; simp [h]
  have hf2 := hfcode
  simp only [CodeAt, doFootCheckCode, UInt16.reduceAdd] at hf2
  have ht2 := htcode
  simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at ht2
  replace hf2 := fun (_ : Unit) => hf2
  replace ht2 := fun (_ : Unit) => ht2
  simp only [coinTile, bne] at hc
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD06, l, x, k, sp, p⟩, R, prg, cyc, false⟩).2 = f
  sym_run hrun [hf2 (), ht2 (), hrtsb, hI, bbFlags, bbYAdd, bbRam, bbNybble, bbXPos, bbYPos, bbPage,
      bbTile_wr, bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs,
      bbColumn_wrs] until [56602, 56605, 56670]
    calls [bbFeet_call]
  all_goals
    intros
    clear hf2 ht2 hfcode htcode hbcode hbacode
    subst hrun
    (try simp only [bne] at *)
    first
    | (exfalso
       simp only [bne, bbRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
          bbYPos, bbPage, bbFlags] at *
       bv_decide (config := { enums := false }))
    | skip
    call_fuel
    refine ⟨_, rfl, ?_⟩
    subst_vars
    simp only [FBPost]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, fun h2 => ?_⟩, ?_, ?_, ?_, fun i h1 h2 h3 => ?_⟩, fun eq i hi => ?_⟩
    all_goals try (subst sp; simp only [callerByte] at hi)
    all_goals
      (try simp only [bne, bbRam, bbTile, bbAddr, bbRow, bbLo, bbColumn, bbXSum, bbNybble, bbXAdd, bbYAdd, bbXPos,
        bbYPos, bbPage, bbFlags] at *)
      (try sym_exec [bne])
      try (fun_congr; bv_decide (config := { enums := false }))

theorem footB (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDD06 ≤ a && a ≤ 0xDD1D || a == 0xDD5E || 0xDF8B ≤ a && a ≤ 0xDFB8 ||
      0xE3B0 ≤ a && a ≤ 0xE431 || 0x9BDD ≤ a && a ≤ 0x9BF5) = true → a ≠ stop)
    (m : Nat) (l x k sp p : UInt8) (R prg : UInt16 → UInt8) (cyc : UInt64)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hI : (p &&& 4 == 0) = false) (hk : k < 0x11)
    (hc : (l == 0 && coinTile (bbTile prg R 0 (k + 1))) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 100)).run ⟨⟨0xDD06, l, x, k, sp, p⟩, R, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ FBPost sp l k R prg t := by
  obtain ⟨j,t,run,out,_⟩ := footB_saved stop hstop m l x k sp p R prg cyc hfcode htcode hbcode hbacode hI hk hc
  exact ⟨j,t,run,out⟩

#print axioms footA_saved

end Smb.Model.Game.BonusFoot
