import Smb.Model.Game.BonusHeadRom
import Smb.Model.Game.BonusCoinLink
import Smb.Sim.Bgc.Plain

/-! The small head-coin subcase. Prologue and stack lemmas adapted from
old BonusL1Head/BonusL2Caller and the current Bgc.Call. -/
namespace Smb.Model.Game.BonusHead
open Smb Smb.Routine Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Symbolic Smb.Sim Smb.Sim.Bgc Smb.Model.Game.BonusHead.Rom Smb.Routine.BonusHandleCoin
open Smb.Routine.BonusGiveCoin Smb.Routine.FlagTally Smb.Routine.BonusCoinPath
set_option maxRecDepth 16000

theorem tR_congr {r r' : UInt16 → UInt8} (h : ∀ a ∈ BonusHandleCoin.bonusTCells, r' a = r a) : tR r' = tR r := by
  simp only [BonusHandleCoin.bonusTCells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23⟩ := h
  simp only [tR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23]

theorem tR_pixel (ram : UInt16 → UInt8) (h : ram 0x6D = 0) : (tR ram).pixel = (ram 0x86).toNat := by
  simp only [T.pixel, tR, h]
  have := UInt8.toNat_lt (ram 0x86)
  have h4 := UInt8.toNat_lt (ram 0x400)
  generalize ram 0x86 = a at *
  generalize ram 0x400 = b at *
  rw [show ((0 : UInt8).toUInt32 <<< 16 ||| a.toUInt32 <<< 8 ||| b.toUInt32) >>> 8 = a.toUInt32 by bv_decide]
  simp

def callerByte (i : UInt16) (engine : Bool := false) : Bool := (engine && i == 0x0E) || i == 0x0A || i == 0x0D || i == 0xB5 || i == 0x26 || i == 0x27 || i == 0x772 || i == 0x756 || i == 0x74E || (0x1F6 ≤ i && i ≤ 0x1F9)

def CallerKept (r out : UInt16 → UInt8) (engine : Bool := false) : Prop := ∀ i, callerByte i engine = true → out i = r i

theorem hc_outside {engine : Bool} (i : UInt16) (h : callerByte i engine = true) : hcW 0xF5 i = false := by
  simp only [callerByte, hcW, gocW, writtenY, inMods, digA, sk] at *
  bv_decide (config := {enums := false})

/-- At the coin-handler RTS the controller and both return addresses are intact. -/
theorem coin_caller_kept {engine : Bool} {r prg : UInt16 → UInt8} {u : Plain}
    (buf : inBuf (erAddr r) = true) (post : HcPost 0xF5 r prg u) : CallerKept r u.ram engine := by
  intro i h
  apply post.2.2.2 i _ (hc_outside i h)
  intro eq
  subst i
  simp only [inBuf, callerByte] at buf h
  bv_decide (config := {enums := false})

/-- Head probes use the stack below the return addresses. This also covers coins. -/
theorem head_caller_kept {engine : Bool} (y : UInt8) (ram prg : UInt16 → UInt8) :
    CallerKept ram (headPart_ram y 0xF5 ram prg) engine := by
  intro i h
  simp only [callerByte] at h
  sym_exec [headPart_ram, bbFlags, bbRam, bbYPos, bbYAdd, bbNybble, bbXPos, bbPage, bbTile_wr,
    bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs, bbColumn_wrs, bne]
  all_goals bv_decide (config := {enums := false})

set_option linter.unusedVariables false in
theorem rts_coin (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xBC48) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x3C48 = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xBC48, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xBC48, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []


def rom : UInt16 → UInt8 := Smb.Exec.Play.cart

/-- Runtime head-probe conditions and the two resource conditions of HandleCoinMetatile. -/
structure HeadRoom (r : Ram) : Prop where
  enabled : r 0x716 = 0
  engine : r 0x0E = 8
  dry : r 0x704 = 0
  small : r 0x754 = 1
  crouch : r 0x714 = 0
  page : r 0x6D = 0
  ypage : r 0xB5 = 1
  low : 0x10 ≤ r 0xCE
  high : r 0xCE < 0xCF
  vram : r 0x300 ≤ 0xE0
  player : r 0x753 = 0
  coin : coinT (tileAt (bufMapOf r) (tR r) 8 18) = true

def headCell (r : Ram) := cellAddr (((r 0x86).toNat + 8) / 16) (rowN (r 0xCE) 18 / 16)

private theorem row_bound (y : UInt8) (lo : 16 ≤ y) (hi : y < 207) : rowN y 18 < 208 := by
  have all : ∀ k : Fin 256, 16 ≤ k.val → k.val < 207 → rowNat k.val 18 < 208 := by native_decide
  exact all ⟨_,UInt8.toNat_lt y⟩ (UInt8.le_iff_toNat_le.mp lo) (UInt8.lt_iff_toNat_lt.mp hi)

theorem headCell_range (r : Ram) (h : HeadRoom r) : inBuf (headCell r) = true := by
  have row := row_bound _ h.low h.high
  have bounds := cellAddr_in (((r 0x86).toNat + 8) / 16) (rowN (r 0xCE) 18 / 16) (by omega)
  change (decide (_ ≤ _) && decide (_ ≤ _)) = true
  unfold headCell
  rw [decide_eq_true bounds.1, decide_eq_true bounds.2]; rfl

private theorem address_bytes : ∀ x y : Fin 256,
    let pos := x.val.toUInt8
    let height := y.val.toUInt8
    let col := colR pos 8
    let lo := (col &&& 15) + (bif col >>> 4 == 0 then 0 else 0xD0)
    (0x500 ||| lo.toUInt16) + (rowR height 18).toUInt16 =
      cellAddr ((x.val + 8) / 16) (rowN height 18 / 16) := by native_decide

theorem address (r : Ram) (page : r 0x6D = 0) :
    bbAddr rom r 0 (bbOffset rom 2) = headCell r := by
  have xa : bbXAdd rom (bbOffset rom 2) = 8 := by native_decide
  have ya : bbYAdd rom (bbOffset rom 2) = 18 := by native_decide
  have a := address_bytes ⟨_, UInt8.toNat_lt (r 0x86)⟩ ⟨_, UInt8.toNat_lt (r 0xCE)⟩
  simp only [UInt8.ofNat_toNat] at a
  simpa only [bbAddr, bbLo, bbRow, bbColumn, bbXSum, xa, ya, show bbPage r 0 = 0 from page,
    show bbXPos r 0 = r 0x86 by rfl, show bbYPos r 0 = r 0xCE by rfl,
    show (5 : UInt16) <<< 8 = 1280 by decide, UInt8.zero_add, headCell, colR, rowR] using a

theorem prologue (r : Ram) (h : HeadRoom r) :
    tR (bgRam r) = cColl (c1 (tR r)) := by
  rw [Bgc.bgRam_eq]
  have en : bgcEnter r = true := by simp [bgcEnter, h.enabled, h.engine]
  unfold cColl c1
  by_cases s : (r 0x1D == 0 || r 0x1D == 3) = true
  · simp [tR, bgcPre, en, h.ypage, h.dry, s]
  · simp [tR, bgcPre, en, h.ypage, h.dry, Bool.eq_false_iff.mpr s]

private theorem mask_inBuf (i : UInt16) (buf : inBuf i = true) : i &&& 0x7ff = i := by
  revert buf; simp only [inBuf]; bv_decide

theorem head_tile (r : Ram) (h : HeadRoom r) :
    tileAt (bufMapOf r) (tR r) 8 18 = r (headCell r) := by
  have row := row_bound _ h.low h.high
  have px := tR_pixel r h.page
  change (if rowN (r 0xCE) 18 ≥ 208 then 0 else (bufMapOf r).tile (((tR r).pixel + 8) / 16)
    (rowN (r 0xCE) 18 / 16)) = _
  rw [ite_eq_right (by omega), px, tile_bufMap]
  · rfl
  · have := UInt8.toNat_lt (r 0x86); omega
  · omega

theorem bg_cell (r : Ram) : headCell (bgRam r) = headCell r := by
  simp only [headCell,Bgc.bgRam_eq,bgcPre_other (i := 0x86) r (by decide) (by decide),
    bgcPre_other (i := 0xCE) r (by decide) (by decide)]

theorem pro_keep (r : Ram) (i : UInt16) (h : inBuf i = true) : bgRam r i = r i := by
  rw [Bgc.bgRam_eq]; apply bgcPre_other <;> revert h <;> simp only [inBuf] <;> bv_decide

theorem size {r : Ram} (h : HeadRoom r) : bgY r = 2 := by
  rw [Bgc.bgY_eq]; unfold bgcY
  rw [bgcPre_other r (i := 0x754) (by decide) (by decide), h.small]
  simp only [show ((1 : UInt8) != 0) = true by decide, Bool.or_true, Bool.cond_true]

private theorem probe (r : Ram) (h : HeadRoom r) : headProbed rom (bgRam r) = true := by
  have tbl : rom 0x5C63 = 16 := by native_decide
  unfold headProbed
  simp (disch := decide) only [Bgc.bgRam_eq, bgcPre_other, h.crouch, h.small]
  change decide (rom 0x5C63 ≤ r 0xCE) = true
  rw [tbl]; exact decide_eq_true h.low

theorem hit (r : Ram) (h : HeadRoom r) :
    headCoin rom (bgRam r) (bgY r) = true := by
  have page : bgRam r 0x6D = 0 := by
    rw [Bgc.bgRam_eq, bgcPre_other _ (by decide) (by decide)]; exact h.page
  have b := headCell_range _ h
  have tc := h.coin
  rw [head_tile _ h] at tc
  simp only [headCoin, probe r h, Bool.true_and, size h, headTile, bbTile, address _ page,
    bg_cell, mask_inBuf _ b, pro_keep _ _ b]
  exact tc

end Smb.Model.Game.BonusHead
