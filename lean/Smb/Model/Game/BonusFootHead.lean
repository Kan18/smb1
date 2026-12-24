import Smb.Model.Game.BonusHead

/-! Adapted from old BonusL1Head. Only the small-player pickup paths are imported. -/
namespace Smb.Model.Game.BonusFoot
open Smb Smb.Routine Smb.Symbolic Smb.Movement Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
theorem probe_tile (prg r : Ram) (k : UInt8) (t : T) (px : t.pixel = (r 0x86).toNat)
    (y : t.s.y = r 0xCE) (pg : r 0x6D = 0) (xlim : bbXAdd prg k < 16) (ylim : bbYAdd prg k < 64)
    (row : rowNat (r 0xCE).toNat (bbYAdd prg k).toNat < 208) :
    bbTile prg r 0 k = tileAt (bufMapOf r) t (bbXAdd prg k).toNat (bbYAdd prg k).toNat :=
  bbTile_tileAt prg r k t px y pg xlim ylim row

theorem bbAddr_cellAddr (prg ram : UInt16 → UInt8) (k : UInt8) (hpage : ram 0x6D = 0)
    (hxa : bbXAdd prg k < 16) (hya : bbYAdd prg k < 0x40)
    (hrow : rowNat (ram 0xCE).toNat (bbYAdd prg k).toNat < 0xD0) :
    bbAddr prg ram 0 k &&& 0x7FF = cellAddr (((ram 0x86).toNat + (bbXAdd prg k).toNat) / 16)
      (rowNat (ram 0xCE).toNat (bbYAdd prg k).toNat / 16) ∧
    ((ram 0x86).toNat + (bbXAdd prg k).toNat) / 16 < 32 ∧ rowNat (ram 0xCE).toNat (bbYAdd prg k).toNat / 16 < 13 := by
  have hxa' : (bbXAdd prg k).toNat < 16 := by have := UInt8.lt_iff_toNat_lt.mp hxa; simpa using this
  have hya' : (bbYAdd prg k).toNat < 64 := by have := UInt8.lt_iff_toNat_lt.mp hya; simpa using this
  obtain ⟨hc32, hcm, hcl⟩ := col_cases ⟨(ram 0x86).toNat, UInt8.toNat_lt _⟩ ⟨(bbXAdd prg k).toNat, hxa'⟩
  obtain ⟨hr13, hrr⟩ := row_cases ⟨(ram 0xCE).toNat, UInt8.toNat_lt _⟩ ⟨(bbYAdd prg k).toNat, hya'⟩ hrow
  simp only [UInt8.ofNat_toNat] at hcm hcl hrr
  refine ⟨?_, hc32, hr13⟩
  unfold cellAddr
  rw [hcm, hrr, toUInt16_add8]
  have e86 : bbXPos ram 0 = ram 0x86 := rfl
  have eCE : bbYPos ram 0 = ram 0xCE := rfl
  have e6D : bbPage ram 0 = 0 := hpage
  unfold bbAddr bbLo bbRow bbColumn bbXSum
  rw [e86, eCE, e6D]
  simp only [colR, rowR] at hcl ⊢
  generalize ram 0x86 = X at *
  generalize ram 0xCE = Y at *
  generalize bbXAdd prg k = XA at *
  generalize bbYAdd prg k = YA at *
  by_cases hc : ((((bif XA.toUInt16 + X.toUInt16 > 0xFF then (1 : UInt8) else 0) &&& 1) <<< 4 |||
      (XA + X) >>> 4) >>> 4 = 0)
  · rw [if_pos (by rw [hcl]; exact hc)]
    revert hc hxa hya; bv_decide
  · rw [if_neg (by rw [hcl]; exact hc)]
    revert hc hxa hya; bv_decide


section pre
variable (ram : UInt16 → UInt8) (h716 : ram 0x716 = 0) (he : ram 0x0E = 8)
include h716 he

set_option maxHeartbeats 8000000 in
theorem bgPre_pc_eq : bgPre_pc ram = bif ram 0xB5 == 1 && ram 0xCE < 0xCF then 0xDC98 else 0xDC97 := by
  simp only [bgPre_pc, bgPre_c0, bgPre_c1, bgPre_c2, bgPre_c3, bgPre_c4, bgPre_c5, bgPre_c6, bgPre_c7, bgPre_c8,
    bgPre_c9, bgPre_c10, bgPre_c11, bgPre_c12, bgPre_c13]
  sym_exec [bne, h716, he] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 8000000 in
theorem bgPre_1D (hs : ram 0x704 = 0) :
    bgPre_ram ram 0x1D = bif ram 0x1D == 0 || ram 0x1D == 3 then 2 else ram 0x1D := by
  simp only [bgPre_ram, bgPre_c0, bgPre_c1, bgPre_c2, bgPre_c3, bgPre_c4, bgPre_c5, bgPre_c6, bgPre_c7, bgPre_c8,
    bgPre_c9, bgPre_c10, bgPre_c11, bgPre_c12, bgPre_c13]
  sym_exec [bne, h716, he, hs] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 8000000 in
theorem bgPre_490 : bgPre_ram ram 0x490 = bif ram 0xB5 == 1 then 0xFF else ram 0x490 := by
  simp only [bgPre_ram, bgPre_c0, bgPre_c1, bgPre_c2, bgPre_c3, bgPre_c4, bgPre_c5, bgPre_c6, bgPre_c7, bgPre_c8,
    bgPre_c9, bgPre_c10, bgPre_c11, bgPre_c12, bgPre_c13]
  sym_exec [bne, h716, he] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

end pre

theorem bgPre_cell' (ram : UInt16 → UInt8) (i : UInt16) (hne : i ≠ 0x1D) (hne2 : i ≠ 0x490) :
    bgPre_ram ram i = ram i := by
  apply bgPre_ram_frame
  simp only [bgPre_writes]
  bv_decide (config := { enums := false })

theorem bgRam_eq (R : UInt16 → UInt8) (i : UInt16) : bgRam R i = bgPre_ram R i := by
  show bgSize_ram (bgPre_ram R) i = bgPre_ram R i
  delta bgSize_ram; rfl

set_option maxHeartbeats 8000000 in
theorem bgSize_y_small (r : UInt16 → UInt8) (h : r 0x754 = 1) : bgSize_y r = 2 := by
  delta bgSize_y
  simp only [bgSize_c0, bgSize_c1]
  sym_exec [bne, h] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

theorem bgY_small (ram : UInt16 → UInt8) (h : ram 0x754 = 1) : bgY ram = 2 :=
  bgSize_y_small _ (by rw [bgPre_cell' ram _ (by decide) (by decide)]; exact h)

theorem small_adders {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) :
    bbOffset prg 2 = 0x0E ∧ bbXAdd prg 0x0E = 8 ∧ bbYAdd prg 0x0E = 0x12 ∧
    bbXAdd prg 0x0F = 3 ∧ bbYAdd prg 0x0F = 0x20 ∧ bbXAdd prg 0x10 = 0x0C ∧ bbYAdd prg 0x10 = 0x20 ∧
    bbXAdd prg 0x11 = 2 ∧ bbYAdd prg 0x11 = 0x18 ∧ bbXAdd prg 0x12 = 2 ∧ bbYAdd prg 0x12 = 0x18 ∧
    bbXAdd prg 0x13 = 0x0D ∧ bbYAdd prg 0x13 = 0x18 ∧ bbXAdd prg 0x14 = 0x0D ∧ bbYAdd prg 0x14 = 0x18 := by
  simp only [CodeAt, adderCode, blockBufferCode, UInt16.reduceAdd] at hacode hbcode
  simp [bbOffset, bbXAdd, bbYAdd, hacode, hbcode]

theorem solidTile_eq (t : UInt8) : solidTile t = solidT t := by
  have h : t >>> 6 = 0 ∨ t >>> 6 = 1 ∨ t >>> 6 = 2 ∨ t >>> 6 = 3 := by bv_decide
  simp only [solidTile, solidT, tgroup]
  rcases h with h | h | h | h <;> simp [h, tbl5]

theorem coinTile_eq (t : UInt8) : coinTile t = coinT t := rfl

set_option maxRecDepth 100000 in
theorem row_head' : ∀ n, n < 256 → 0x10 ≤ n → n < 0xCF → rowNat n 0x12 < 0xD0 := by decide

theorem row_head (y : UInt8) (h1 : 0x10 ≤ y) (h2 : y < 0xCF) : rowNat y.toNat 0x12 < 0xD0 :=
  row_head' y.toNat (UInt8.toNat_lt y) (by have := UInt8.le_iff_toNat_le.mp h1; simpa using this)
    (by have := UInt8.lt_iff_toNat_lt.mp h2; simpa using this)

/-- **The head probe reads `tileAt _ _ 8 $12`** on the buffer as a map. -/
theorem headTile_tileAt {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (R : UInt16 → UInt8) (hpage : R 0x6D = 0)
    (h1 : 0x10 ≤ R 0xCE) (h2 : R 0xCE < 0xCF) :
    headTile prg R 2 = tileAt (bufMapOf R) (tR R) 8 0x12 ∧
    bbAddr prg R 0 0x0E &&& 0x7FF = cellAddr (((R 0x86).toNat + 8) / 16) (rowNat (R 0xCE).toNat 0x12 / 16) := by
  obtain ⟨ho, hx, hy, -⟩ := small_adders hacode hbcode
  have hrow : rowNat (R 0xCE).toNat (bbYAdd prg 0x0E).toNat < 0xD0 := by rw [hy]; exact row_head _ h1 h2
  refine ⟨?_, ?_⟩
  · unfold headTile; rw [ho]
    have xt : Smb.Exec.Routine.bbXAdd prg 0x0E = 8 := hx
    have yt : Smb.Exec.Routine.bbYAdd prg 0x0E = 18 := hy
    have e := bbTile_tileAt prg R 0x0E (tR R) (tR_pixel R hpage) rfl hpage
      (by rw [xt]; decide) (by rw [yt]; decide) hrow
    rw [xt,yt] at e
    exact e
  · have := (bbAddr_cellAddr prg R 0x0E hpage (by rw [hx]; decide) (by rw [hy]; decide) hrow).1
    rw [hx, hy] at this; exact this

/-- The head probe's height test, for small Mario not crouching: `Y ≥ $10`. -/
theorem headProbed_small {prg : UInt16 → UInt8} (hucode : CodeAt prg 0x5C62 upperExtCode) (R : UInt16 → UInt8)
    (h754 : R 0x754 = 1) (h714 : R 0x714 = 0) : headProbed prg R = decide (0x10 ≤ R 0xCE) := by
  simp only [CodeAt, upperExtCode, UInt16.reduceAdd] at hucode
  simp [headProbed, h754, h714, hucode]

/-! ## The head check's outcomes in the model -/

section headModel
variable {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode) (hbcode : CodeAt prg 0x63B0 blockBufferCode)
  (hucode : CodeAt prg 0x5C62 upperExtCode) (R : UInt16 → UInt8) (hpage : R 0x6D = 0) (h754 : R 0x754 = 1)
  (h714 : R 0x714 = 0) (hcf : R 0xCE < 0xCF)
include hacode hbcode hucode hpage h754 h714 hcf

theorem headCoin_model :
    headCoin prg R 2 = ((tR R).s.y ≥ 0x10 && coinT (tileAt (bufMapOf R) (tR R) 8 0x12)) := by
  unfold headCoin
  rw [headProbed_small hucode R h754 h714]
  by_cases h1 : 0x10 ≤ R 0xCE
  · rw [(headTile_tileAt hacode hbcode R hpage h1 hcf).1]; simp [tR, h1, coinTile_eq]
  · simp [tR, h1]


end headModel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
/-- With no brick hit, the head check leaves `Player_Y_Speed` at `headSpeed` (1 on a bump, else as it was). -/
theorem headPart_9F (y sp : UInt8) (ram prg : UInt16 → UInt8)
    (htbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
    (hh : headHit prg ram y = false) :
    headPart_ram y sp ram prg 0x9F = headSpeed prg ram y := by
  obtain ⟨h1, h2, h3, h4⟩ := htbl
  revert hh
  sym_exec [headPart_ram, headPart_c0, headPart_c1, headPart_c2, headPart_c3, headPart_c4, headPart_c5, headPart_c6,
    headPart_c7, headPart_c8, headPart_c9, headPart_c10, headPart_c11, headPart_c12, headPart_c13, headPart_c14,
    headPart_c15, headPart_c16, headPart_c17, headPart_c18, headPart_c19, headPart_c20, headHit, headSpeed, headBumps,
    headBlocked, headProbed, headTile, coinTile, solidTile, bbOffset, bbFlags, bbRam, bbYPos, bbYAdd, bbNybble, bbXPos,
    bbPage, bbTile_wr, bbRow_wr, bbLo_wr, bbXSum_wr, bbColumn_wr, bbTile_wrs, bbRow_wrs, bbLo_wrs, bbXSum_wrs,
    bbColumn_wrs, bne]
  fun_congr
  all_goals bv_decide (config := { enums := false })

/-! ## The prologue in the model -/

theorem bgRam_keep (ram : UInt16 → UInt8) (i : UInt16) (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgRam ram i = ram i := by
  rw [bgRam_eq, bgPre_cell' ram i h1 h2]

theorem bufMapOf_bgRam (ram : UInt16 → UInt8) : bufMapOf (bgRam ram) = bufMapOf ram :=
  bufMapOf_congr fun i h1 h2 => bgRam_keep ram i (by intro e; subst e; revert h1; decide)
    (by intro e; subst e; revert h1; decide)

/-! ## No brick hit: the model -/

/-- With no coin and no brick hit at the head, the model's head check sets `vy` to the ROM's `headSpeed`. -/
theorem headCheck_none_model {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hucode : CodeAt prg 0x5C62 upperExtCode) (R : UInt16 → UInt8)
    (hpage : R 0x6D = 0) (h754 : R 0x754 = 1) (h714 : R 0x714 = 0) (hcf : R 0xCE < 0xCF) (h74E : R 0x74E ≠ 0)
    (hh : headHit prg R 2 = false) :
    headCheck (bufMapOf R) (tR R) = { tR R with s := { (tR R).s with vy := headSpeed prg R 2 } } := by
  unfold headHit headSpeed headBumps headBlocked at *
  rw [headProbed_small hucode R h754 h714] at *
  by_cases h1 : 0x10 ≤ R 0xCE
  · have ht := (headTile_tileAt hacode hbcode R hpage h1 hcf).1
    unfold headTile at hh ⊢
    rw [show bbTile prg R 0 (bbOffset prg 2) = headTile prg R 2 from rfl, ht] at hh ⊢
    rw [solidTile_eq] at hh ⊢
    simp only [coinTile_eq] at hh ⊢
    unfold headCheck
    generalize tileAt (bufMapOf R) (tR R) 8 0x12 = c at hh ⊢
    have hy : (tR R).s.y ≥ 0x10 := h1
    simp only [hy, ite_true]
    have e74 : (R 0x74E == 0) = false := by simp [h74E]
    simp only [tR, e74] at hh ⊢
    by_cases a1 : c = 0 <;> by_cases a2 : coinT c = true <;> by_cases a3 : 0x80 ≤ R 0x9F <;>
      by_cases a4 : 4 ≤ R 0xCE &&& 15 <;> by_cases a5 : solidT c = true <;> by_cases a6 : R 0x784 = 0 <;>
      simp_all [-UInt8.not_le]
  · have hy : ¬ ((tR R).s.y ≥ 0x10) := h1
    unfold headCheck
    simp [hy, h1]
    rfl

/-! ## The head part, from the routine's entry -/

open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusCoinPath Smb.Model.Game.BonusHead.Rom
  Smb.Routine.BonusHandleCoin

/-- What the routine may have written by `DoFootCheck`: scratch, `Player_Y_Speed`, `$EB`, the sound queues, the state
and `$0490` (the prologue), the bounce timer, the stack page, the VRAM buffer, and the block
buffer. -/
def W1 (i : UInt16) : Bool :=
  i ≤ 7 || i == 0x9F || i == 0xEB || i == 0xFE || i == 0xFF || i == 0x1D || i == 0x490 || i == 0x784 ||
  (0x100 ≤ i && i < 0x200) || (0x300 ≤ i && i ≤ 0x3FF) || (0x500 ≤ i && i ≤ 0x69F)

/-- At `DoFootCheck` (`$DCF6`) with `S` restored: `tR` is `t3`, the block buffer is `buf`'s, `$EB` small Mario's
adder offset, and nothing outside `W1` changed. -/
def HeadPost (sp : UInt8) (ram prg : UInt16 → UInt8) (t3 : T) (buf : UInt16 → UInt8) (u : Plain) : Prop :=
  Frame sp prg u ∧ u.regs.pc = 0xDCF6 ∧ tR u.ram = t3 ∧ u.ram 0xEB = 0x0E ∧
  (∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → u.ram i = buf i) ∧ (∀ i, W1 i = false → u.ram i = ram i)

theorem headKeeps_of_W1 (i : UInt16) (h : W1 i = false) : headKeeps i = true ∧ i ≠ 0x1D ∧ i ≠ 0x490 := by
  simp only [W1, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq] at h
  refine ⟨?_, ?_, ?_⟩
  · simp only [headKeeps, bne]; revert h; bv_decide
  · intro e; subst e; simp at h
  · intro e; subst e; simp at h

/-- After the head part (no coin, no hit), `tR` has the ROM's `headSpeed`. -/
theorem tR_headPart (y sp p : UInt8) (R prg : UInt16 → UInt8) (hI : (p &&& 4 == 0) = false) (v : UInt8)
    (h9F : headPart_ram y sp R prg 0x9F = v) :
    tR (headPart_ram y sp R prg) = { tR R with s := { (tR R).s with vy := v } } := by
  have hk := headPart_keeps y sp p R prg hI
  simp (disch := (simp only [headKeeps, bne]; decide)) only [tR, hk, h9F]

theorem bbAddr_lt (prg ram : UInt16 → UInt8) (k : UInt8) : bbAddr prg ram 0 k &&& 0x7FF = bbAddr prg ram 0 k := by
  unfold bbAddr; generalize bbLo prg ram 0 k = a; generalize bbRow prg ram 0 k = b; bv_decide

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop) (sp : UInt8)
  (ram prg : UInt16 → UInt8)
  (hprecode : CodeAt prg 0x5C64 bgPreCode) (hszcode : CodeAt prg 0x5C98 bgSizeCode)
  (hgcode : CodeAt prg 0x5CAB gbbAdrCode) (hhcode : CodeAt prg 0x5CBA headChkCode)
  (htcode : CodeAt prg 0x5F8B tileClassCode) (hacode : CodeAt prg 0x63AD adderCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (hucode : CodeAt prg 0x5C62 upperExtCode)
  (h716 : ram 0x716 = 0) (he : ram 0x0E = 8) (hs : ram 0x704 = 0) (h754 : ram 0x754 = 1) (h714 : ram 0x714 = 0)
  (hpage : ram 0x6D = 0) (hB5 : ram 0xB5 = 1) (hcf : ram 0xCE < 0xCF) (h74E : ram 0x74E ≠ 0)
include hstop hprecode hszcode hgcode hhcode htcode hacode hbcode hbacode hucode h716 he hs h754 h714 hpage hB5 hcf
  h74E

set_option maxHeartbeats 4000000 in
/-- **No coin and no brick at the head**: from `$DC64` to `DoFootCheck` with `tR` the model's `headCheck` of `t2`
and the block buffer as it was. -/
theorem l1HeadNone_ram (hnc : headCoin prg (bgRam ram) 2 = false) (hnh : headHit prg (bgRam ram) 2 = false)
    (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach stop (40 + (20 + 120)) ⟨⟨0xDC64, a, x, y, sp, p⟩, ram, prg, cyc, false⟩
      (fun u => HeadPost sp ram prg (headCheck (bufMapOf ram) (tR (bgRam ram))) ram u ∧ u.ram 0x300 = ram 0x300 ∧ u.ram = headCoinRam sp ram prg) := by
  have hY : bgY ram = 2 := bgY_small ram h754
  have hgo : bgPre_pc ram = 0xDC98 := by
    rw [bgPre_pc_eq ram h716 he, hB5]; simp [hcf]
  have htab : bbOffset prg (bgY ram) < 0x10 := by rw [hY, (small_adders hacode hbcode).1]; decide
  have htbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4 := by
    have h := htcode; simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h; simp [h]
  have hnh' : headHit prg (bgRam ram) (bgY ram) = false := by rw [hY]; exact hnh
  have hnc' : headCoin prg (bgRam ram) (bgY ram) = false := by rw [hY]; exact hnc
  have hsp' := headPart_sp (bgY ram) sp p (bgRam ram) prg hI htbl hnh'
  have hst : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop := hstop
  refine Reach.trans (reach_of_call (fun m => bgPre_go_call stop
    (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m a x y sp p ram prg cyc false hprecode hI hgo)) ?_
  rintro _ ⟨p1, rfl, hI1⟩
  refine Reach.trans (reach_of_call (fun m => bgSize_call stop
    (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m _ _ _ _ p1 _ prg _ _ hszcode hI1)) ?_
  rintro _ ⟨p2, rfl, hI2⟩
  refine (reach_of_call (fun m => by
    have := headPart_call stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m
      (bgSize_a (bgPre_ram ram)) (bgSize_x (bgPre_x x)) (bgY ram) (bgSize_s (bgPre_s sp)) p2 (bgRam ram) prg
      (bgSize_cyc (bgPre_ram ram) (bgPre_cyc ram cyc)) (bgSize_bad (bgPre_bad false)) hgcode hhcode htcode hbcode
      hbacode hI2 htab
    simp only [bgSize_pc] at this ⊢
    exact this)).imp ?_
  rintro _ ⟨p3, rfl, hI3⟩
  rw [hnc', hnh']
  simp only [Bool.cond_false]
  have hs3 : headPart_s (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = sp := by
    rw [bgSize_s_eq, bgPre_s_eq]; exact hsp'
  have hb3 : headPart_bad (bgSize_bad (bgPre_bad false)) = false := by
    delta headPart_bad bgSize_bad bgPre_bad; rfl
  have e : headPart_ram (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = headCoinRam sp ram prg := by
    unfold headCoinRam; rw [bgSize_s_eq, bgPre_s_eq]
  rw [hs3, hb3, e]
  have hk : ∀ i, headKeeps i = true → headCoinRam sp ram prg i = bgRam ram i := fun i hi =>
    headPart_keeps (bgY ram) sp p (bgRam ram) prg hI i hi
  have hR6D : bgRam ram 0x6D = 0 := by rw [bgRam_keep ram _ (by decide) (by decide)]; exact hpage
  have hR754 : bgRam ram 0x754 = 1 := by rw [bgRam_keep ram _ (by decide) (by decide)]; exact h754
  have hR714 : bgRam ram 0x714 = 0 := by rw [bgRam_keep ram _ (by decide) (by decide)]; exact h714
  have hRcf : bgRam ram 0xCE < 0xCF := by rw [bgRam_keep ram _ (by decide) (by decide)]; exact hcf
  have hR74E : bgRam ram 0x74E ≠ 0 := by rw [bgRam_keep ram _ (by decide) (by decide)]; exact h74E
  refine ⟨⟨⟨rfl, rfl, rfl, hI3⟩, rfl, ?_, ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩, ?_, rfl⟩
  · have h9F : headCoinRam sp ram prg 0x9F = headSpeed prg (bgRam ram) 2 := by
      unfold headCoinRam; rw [← hY]; exact headPart_9F _ _ _ _ htbl hnh'
    unfold headCoinRam at h9F ⊢
    rw [tR_headPart _ _ p _ _ hI _ h9F, ← bufMapOf_bgRam ram,
      headCheck_none_model hacode hbcode hucode _ hR6D hR754 hR714 hRcf hR74E hnh]
  · dsimp only; unfold headCoinRam; rw [headPart_eb, hY]; exact (small_adders hacode hbcode).1
  · dsimp only; rw [hk i (by simp only [headKeeps, bne]; revert h1 h2; bv_decide),
      bgRam_keep ram i (by intro e; subst e; revert h1; decide) (by intro e; subst e; revert h1; decide)]
  · dsimp only; obtain ⟨h1, h2, h3⟩ := headKeeps_of_W1 i hi
    rw [hk i h1, bgRam_keep ram i h2 h3]
  · show headCoinRam sp ram prg 0x300 = ram 0x300; rw [hk _ (by decide), bgRam_keep ram _ (by decide) (by decide)]


end

end Smb.Model.Game.BonusFoot
