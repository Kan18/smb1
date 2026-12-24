import Smb.Data.ProofRom
import Smb.Routine.PlayerBG
import Smb.Routine.BonusHandleCoin

/-! Head-coin path and return observations from old Routine/BonusBG, using only its machine dependencies. -/
namespace Smb.Model.Game.BonusHead.Rom
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin
  Smb.Routine.BonusCoinPath

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
/-- On the head-coin path, `headPart` leaves `Player_Y_Speed` alone and `$02`, `$06`, `$07` at the head probe's cell. -/
theorem headPart_coin (y sp : UInt8) (ram prg : UInt16 → UInt8)
    (htbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
    (hc : headCoin prg ram y = true) :
    headPart_ram y sp ram prg 0x9F = ram 0x9F ∧
    headPart_ram y sp ram prg 2 = bbRow prg ram 0 (bbOffset prg y) ∧
    headPart_ram y sp ram prg 6 = bbLo prg ram 0 (bbOffset prg y) ∧
    headPart_ram y sp ram prg 7 = 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := htbl
  revert hc
  sym_exec [headPart_ram, headPart_c0, headPart_c1, headPart_c2, headPart_c3, headPart_c4, headPart_c5, headPart_c6,
    headPart_c7, headPart_c8, headPart_c9, headPart_c10, headPart_c11, headPart_c12, headPart_c13, headPart_c14,
    headPart_c15, headPart_c16, headPart_c17, headPart_c18, headPart_c19, headPart_c20, headCoin, headProbed,
    headTile, coinTile, bbOffset, bbFlags, bbRam, bbYPos, bbYAdd, bbNybble, bbXPos, bbPage, bbTile_wr, bbRow_wr,
    bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs, bbColumn_wrs, bne]
  fun_congr
  all_goals bv_decide (config := { enums := false })

/-- A call theorem's conclusion as a `Reach`. -/
theorem reach_of_call {stop : UInt16} {K : Nat} {s : Plain} {F : UInt8 → Plain}
    (h : ∀ m, ∃ j p', ((CPU.runTo (σ := Plain) stop (m + K)).run s).2 = ((CPU.runTo stop (j + m)).run (F p')).2 ∧
      (p' &&& 4 == 0) = false) :
    Reach stop K s (fun t => ∃ p', t = F p' ∧ (p' &&& 4 == 0) = false) := fun m => by
  obtain ⟨j, p', e, hp⟩ := h m
  exact ⟨j, F p', e, p', rfl, hp⟩

/-- `AwardTouchedCoin`, `$DD1A`: `jmp HandleCoinMetatile`. -/
def awardCode : List UInt8 := smbPrg% 0xDD1A 3

set_option maxHeartbeats 4000000 in
theorem award_base (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDD1A || a == 0xDE05) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5D1A awardCode) (hI : (p &&& 4 == 0) = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0xDD1A, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ t = ⟨⟨0xDE05, a, x, y, sp, p⟩, ram, prg, cyc + 3, false⟩ := by
  simp only [CodeAt, awardCode, UInt16.reduceAdd] at hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 2)).run ⟨⟨0xDD1A, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hI] until 56837
  all_goals
    intros
    clear hcode
    subst hrun
    (try simp only [bne] at *)
    call_fuel
    exact ⟨_, rfl, rfl⟩

/-- The PCs the head-coin path runs through. -/
def headCoinPcs (a : UInt16) : Bool :=
  (0xDC64 ≤ a && a ≤ 0xDD1A) || a == 0xBCED || (0xDF8B ≤ a && a ≤ 0xDFB8) ||
  (0xE3B0 ≤ a && a ≤ 0xE431) || (0x9BDD ≤ a && a ≤ 0x9BF5) || hcPcs a

/-- The RAM at `HandleCoinMetatile` on the head-coin path. -/
noncomputable def headCoinRam (sp : UInt8) (ram prg : UInt16 → UInt8) : UInt16 → UInt8 :=
  headPart_ram (bgY ram) sp (bgRam ram) prg

set_option linter.unusedSectionVars false

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop) (sp : UInt8)
  (ram prg : UInt16 → UInt8)
  (hprecode : CodeAt prg 0x5C64 bgPreCode) (hszcode : CodeAt prg 0x5C98 bgSizeCode)
  (hgcode : CodeAt prg 0x5CAB gbbAdrCode) (hhcode : CodeAt prg 0x5CBA headChkCode)
  (htcode : CodeAt prg 0x5F8B tileClassCode) (hacode : CodeAt prg 0x63AD adderCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (hawcode : CodeAt prg 0x5D1A awardCode)
  (hhc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
  (hpb : CodeAt prg 0x0A97 pbCode)
  (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
  (hdig : CodeAt prg 0x0F68 FlagPost.digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ sp)
  (hv : ram 0x300 ≤ 0xE0) (hcp : ram 0x753 = 0)
  (hgo : bgPre_pc ram = 0xDC98) (hcoin : headCoin prg (bgRam ram) (bgY ram) = true)
  (heb : inBuf (erAddr (headCoinRam sp ram prg)) = true)
include hstop hprecode hszcode hgcode hhcode htcode hacode hbcode hbacode hawcode hhc her hrc hpb hgoc hout hpro hdig
  hera hsp hv hcp hgo hcoin heb

set_option maxHeartbeats 4000000 in
/-- **A head coin**: `PlayerBGCollision` (`$DC64`) runs `HandleCoinMetatile` to `GiveOneCoin`'s `rts`, from the RAM
after the prologue and the head probe (`headCoinRam`). -/
theorem bgHeadCoin (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach stop (40 + (20 + (120 + (2 + 568)))) ⟨⟨0xDC64, a, x, y, sp, p⟩, ram, prg, cyc, false⟩
      (HcPost sp (headCoinRam sp ram prg) prg) := by
  have hy := bgSize_y_lt (bgPre_ram ram)
  have htab : bbOffset prg (bgY ram) < 0x10 := by
    have h := hacode; simp only [CodeAt, adderCode, UInt16.reduceAdd] at h
    have : bgY ram = 0 ∨ bgY ram = 1 ∨ bgY ram = 2 := by unfold bgY; bv_decide
    simp only [bbOffset]
    rcases this with h0 | h0 | h0 <;> rw [h0] <;> simp [h]
  have htbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  have hhit : headHit prg (bgRam ram) (bgY ram) = false := by
    revert hcoin; simp only [headHit, headBlocked, headCoin, coinTile]; intro h
    simp only [Bool.and_eq_true] at h; simp [h.2]
  have hsp' := headPart_sp (bgY ram) sp p (bgRam ram) prg hI htbl hhit
  have hst : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop := hstop
  -- the prologue
  refine Reach.trans (reach_of_call (fun m => bgPre_go_call stop
    (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m a x y sp p ram prg cyc false hprecode hI hgo)) ?_
  rintro _ ⟨p1, rfl, hI1⟩
  -- the size offset
  refine Reach.trans (reach_of_call (fun m => bgSize_call stop
    (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m _ _ _ _ p1 _ prg _ _ hszcode hI1)) ?_
  rintro _ ⟨p2, rfl, hI2⟩
  -- the head probe, to `AwardTouchedCoin`
  have hy' : bgSize_y (bgPre_ram ram) = bgY ram := rfl
  refine Reach.trans (reach_of_call (fun m => by
    have := headPart_call stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m
      (bgSize_a (bgPre_ram ram)) (bgSize_x (bgPre_x x)) (bgY ram) (bgSize_s (bgPre_s sp)) p2 (bgRam ram) prg
      (bgSize_cyc (bgPre_ram ram) (bgPre_cyc ram cyc)) (bgSize_bad (bgPre_bad false)) hgcode hhcode htcode hbcode
      hbacode hI2 htab
    simp only [bgSize_pc] at this ⊢
    exact this)) ?_
  rintro _ ⟨p3, rfl, hI3⟩
  rw [hcoin]
  simp only [Bool.cond_true]
  -- `jmp HandleCoinMetatile`
  have hs3 : headPart_s (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = sp := by
    rw [bgSize_s_eq, bgPre_s_eq]; exact hsp'
  have hb3 : headPart_bad (bgSize_bad (bgPre_bad false)) = false := by
    delta headPart_bad bgSize_bad bgPre_bad; rfl
  rw [hs3, hb3]
  refine Reach.trans (fun m => award_base stop (fun a h => hst a (by revert h; unfold headCoinPcs hcPcs gocPcs; bv_decide))
    m _ _ _ sp p3 _ prg _ hawcode hI3) ?_
  rintro _ rfl
  -- `HandleCoinMetatile`
  have hk : ∀ i, headKeeps i = true → headCoinRam sp ram prg i = bgRam ram i := by
    intro i hi; unfold headCoinRam
    rw [bgSize_s_eq, bgPre_s_eq] at hs3
    exact headPart_keeps (bgY ram) sp p (bgRam ram) prg hI i hi
  have hbg : ∀ i, i ≠ 0x490 → i ≠ 0x1D → bgRam ram i = ram i := by
    intro i h1 h2; unfold bgRam; delta bgSize_ram bgPre_ram
    have a1 : (i == 1168) = false := by simp [h1]
    have a2 : (i == 29) = false := by simp [h2]
    simp [a1, a2]
  have e : headPart_ram (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = headCoinRam sp ram prg := by
    unfold headCoinRam; rw [bgSize_s_eq, bgPre_s_eq]
  rw [e]
  exact handleCoin stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) sp _ prg hhc her hrc hpb
    hgoc hout hpro hdig hera hsp
    (by rw [hk 0x300 (by decide), hbg 0x300 (by decide) (by decide)]; exact hv)
    (by rw [hk 0x753 (by decide), hbg 0x753 (by decide) (by decide)]; exact hcp) heb _ _ _ p3 _ hI3

end

/-- **After a head coin**: the cell the head probe read is 0; Mario's cells (`bonusTCells`) are as after the
prologue (`bgRam`: the state fix and `$0490`); every other block-buffer cell is as it was. -/
theorem bgHeadCoin_cells {sp p : UInt8} {ram prg : UInt16 → UInt8} {t : Plain} (hI : (p &&& 4 == 0) = false)
    (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hcoin : headCoin prg (bgRam ram) (bgY ram) = true)
    (heb : inBuf (erAddr (headCoinRam sp ram prg)) = true) (h : HcPost sp (headCoinRam sp ram prg) prg t) :
    erAddr (headCoinRam sp ram prg) = bbAddr prg (bgRam ram) 0 (bbOffset prg (bgY ram)) ∧
    t.ram (erAddr (headCoinRam sp ram prg)) = 0 ∧ (∀ a ∈ bonusTCells, t.ram a = bgRam ram a) ∧
    (∀ i, inBuf i = true → i ≠ erAddr (headCoinRam sp ram prg) → t.ram i = bgRam ram i) := by
  have htbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  obtain ⟨h9F, h2, h6, h7⟩ := headPart_coin (bgY ram) sp (bgRam ram) prg htbl hcoin
  obtain ⟨hz, hT, hB⟩ := handleCoin_cells heb h
  have hk : ∀ i, headKeeps i = true → headCoinRam sp ram prg i = bgRam ram i := fun i hi =>
    headPart_keeps (bgY ram) sp p (bgRam ram) prg hI i hi
  refine ⟨?_, hz, fun a ha => ?_, fun i hi hn => ?_⟩
  · unfold erAddr bbAddr headCoinRam; rw [h2, h6, h7]; rfl
  · rw [hT a ha]
    by_cases e : a = 0x9F
    · subst e; exact h9F
    · apply hk
      simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at ha
      simp only [headKeeps, bne]
      revert ha e; bv_decide
  · rw [hB i hi hn]; apply hk
    simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq] at hi
    simp only [headKeeps, bne]
    revert hi; bv_decide


end Smb.Model.Game.BonusHead.Rom
