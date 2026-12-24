import Smb.Model.Game.BonusFootProbe
import Smb.Routine.BonusMapKeep

/-! Adapted from old BonusL1Foot and BonusMapKeep. Only the small-player pickup paths are imported. -/
namespace Smb.Model.Game.BonusFoot
open Smb Smb.Routine Smb.Symbolic Smb.Movement Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
export Smb.Routine.BonusMapKeep (feetV)

set_option maxRecDepth 100000 in
theorem climbable_eq' : ∀ n : Fin 256, climbable (UInt8.ofNat n.val) = climbT (UInt8.ofNat n.val) := by decide

theorem climbable_eq (t : UInt8) : climbable t = climbT t := by
  have := climbable_eq' ⟨t.toNat, UInt8.toNat_lt t⟩
  simpa using this

/-- The left and right foot's metatiles, from `DoFootCheck`'s RAM. -/
def fL (prg R : UInt16 → UInt8) : UInt8 := bbTile prg R 0 (R 0xEB + 1)
def fR (prg R : UInt16 → UInt8) : UInt8 := bbTile prg R 0 (R 0xEB + 2)

/-! ## `ImpedePlayerMove` in the model -/

/-- **`ImpedePlayerMove`'s RAM effect is the model's `impede`** (the speed `$80`, which the ROM's sign test and the
model's treat differently, aside). -/
theorem tR_impedeRam (r : UInt16 → UInt8) (side : UInt8) (h80 : r 0x57 ≠ 0x80) :
    tR (impedeRam side r) = impede (tR r) side := by
  unfold impede
  by_cases hs : side = 1
  · subst hs
    by_cases hv : r 0x57 &&& 0x80 = 0
    · have hi : impedeInto 1 r = true := by simp [impedeInto, hv]
      simp [tR, impedeRam, hi, hv]
      bv_decide
    · have hi : impedeInto 1 r = false := by simp [impedeInto, hv]
      simp [tR, impedeRam, hi, hv]
  · have hs' : (side == 1) = false := by simp [hs]
    by_cases hv : (r 0x57 &&& 0x80 != 0 || r 0x57 == 0) = true
    · have hi : impedeInto side r = true := by
        simp only [impedeInto, hs', Bool.cond_false, bne] at hv ⊢; revert hv h80; bv_decide
      simp only [tR, impedeRam, hi, hs', Bool.cond_false, Bool.cond_true] at hv ⊢
      simp [hs, hv]
      bv_decide
    · have hi : impedeInto side r = false := by
        simp only [impedeInto, hs', Bool.cond_false, bne] at hv ⊢; revert hv h80; bv_decide
      simp only [Bool.not_eq_true] at hv
      simp only [tR, impedeRam, hi, hs', Bool.cond_false] at hv ⊢
      simp [hs, hv]

/-! ## The feet read `tileAt _ _ 3 $20` and `tileAt _ _ $0C $20` -/

set_option maxRecDepth 100000 in
theorem row_foot' : ∀ n, n < 256 → n < 0xCF → rowNat n 0x20 < 0xD0 := by decide

theorem row_foot (y : UInt8) (h2 : y < 0xCF) : rowNat y.toNat 0x20 < 0xD0 :=
  row_foot' y.toNat (UInt8.toNat_lt y) (by have := UInt8.lt_iff_toNat_lt.mp h2; simpa using this)

/-- The foot probes' metatiles are the model's, and their cells `tileAt`'s. -/
theorem foot_tileAt {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (R : UInt16 → UInt8) (hpage : R 0x6D = 0) (heb : R 0xEB = 0x0E)
    (hcf : R 0xCE < 0xCF) :
    fL prg R = tileAt (bufMapOf R) (tR R) 3 0x20 ∧ fR prg R = tileAt (bufMapOf R) (tR R) 0x0C 0x20 ∧
    bbAddr prg R 0 0x0F &&& 0x7FF = cellAddr (((R 0x86).toNat + 3) / 16) (rowNat (R 0xCE).toNat 0x20 / 16) ∧
    bbAddr prg R 0 0x10 &&& 0x7FF = cellAddr (((R 0x86).toNat + 0x0C) / 16) (rowNat (R 0xCE).toNat 0x20 / 16) := by
  obtain ⟨-, -, -, hx1, hy1, hx2, hy2, -⟩ := small_adders hacode hbcode
  have hr1 : rowNat (R 0xCE).toNat (bbYAdd prg 0x0F).toNat < 0xD0 := by rw [hy1]; exact row_foot _ hcf
  have hr2 : rowNat (R 0xCE).toNat (bbYAdd prg 0x10).toNat < 0xD0 := by rw [hy2]; exact row_foot _ hcf
  have e1 : R 0xEB + 1 = 0x0F := by rw [heb]; rfl
  have e2 : R 0xEB + 2 = 0x10 := by rw [heb]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold fL; rw [e1, probe_tile prg R 0x0F (tR R) (tR_pixel R hpage) rfl hpage (by rw [hx1]; decide)
      (by rw [hy1]; decide) hr1, hx1, hy1]; rfl
  · unfold fR; rw [e2, probe_tile prg R 0x10 (tR R) (tR_pixel R hpage) rfl hpage (by rw [hx2]; decide)
      (by rw [hy2]; decide) hr2, hx2, hy2]; rfl
  · have := (bbAddr_cellAddr prg R 0x0F hpage (by rw [hx1]; decide) (by rw [hy1]; decide) hr1).1
    rw [hx1, hy1] at this; exact this
  · have := (bbAddr_cellAddr prg R 0x10 hpage (by rw [hx2]; decide) (by rw [hy2]; decide) hr2).1
    rw [hx2, hy2] at this; exact this

/-! ## `ChkFootMTile` (`chkFoot`) on Mario's cells -/

/-- The climb table's entry for a tile's group, as `chkFoot_ram` reads it. -/
abbrev climbAt (prg : UInt16 → UInt8) (a : UInt8) : UInt8 :=
  prg ((57238 : UInt16) + (((a &&& 192) <<< 1 <<< 1 ||| (a &&& 192) >>> 7 &&& 1) <<< 1 ||| (a &&& 192) <<< 1 >>> 7 &&& 1).toUInt16 &&& 32767)

theorem climbAt_eq {prg : UInt16 → UInt8} (hccode : CodeAt prg 0x5F96 climbTilesCode) (a : UInt8) :
    climbAt prg a = climbExt a := by
  simp only [CodeAt, climbTilesCode, UInt16.reduceAdd] at hccode
  obtain ⟨c0, c1, c2, c3, -⟩ := hccode
  have h : a &&& 192 = 0 ∨ a &&& 192 = 64 ∨ a &&& 192 = 128 ∨ a &&& 192 = 192 := by bv_decide
  rcases h with h | h | h | h
  · rw [show climbAt prg a = prg 0x5F96 by simp only [climbAt, h]; rfl, c0]; simp only [climbExt]; revert h; bv_decide
  · rw [show climbAt prg a = prg 0x5F97 by simp only [climbAt, h]; rfl, c1]; simp only [climbExt]; revert h; bv_decide
  · rw [show climbAt prg a = prg 0x5F98 by simp only [climbAt, h]; rfl, c2]; simp only [climbExt]; revert h; bv_decide
  · rw [show climbAt prg a = prg 0x5F99 by simp only [climbAt, h]; rfl, c3]; simp only [climbExt]; revert h; bv_decide

/-- What `ChkFootMTile` may write: scratch, the stack page, Mario's vertical cells (landing), the stomp counter, the
jumpspring's cells, and `ImpedePlayerMove`'s. -/
def chkW (i : UInt16) : Bool :=
  i < 8 || (0x100 ≤ i && i < 0x200) || i == 0xCE || i == 0x9F || i == 0x433 || i == 0x484 || i == 0x1D ||
  i == 0x709 || i == 0x6DB || i == 0x786 || i == 0x70E || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D ||
  i == 0x490 || i == 0xFE || i == 0xFF

set_option maxHeartbeats 40000000 in
theorem chkFoot_caller (a sp : UInt8) (ram prg : UInt16 → UInt8) :
    CallerAt sp ram (chkFoot_ram a sp ram prg) engine := by
  rintro rfl i hi
  simp only [callerByte] at hi
  simp only [chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6,
    chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15,
    chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23,
    chkFoot_c24]
  sym_exec [bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

set_option maxHeartbeats 40000000 in
theorem chkFoot_keep (a sp : UInt8) (ram prg : UInt16 → UInt8) (i : UInt16) (hi : chkW i = false) :
    chkFoot_ram a sp ram prg i = ram i := by
  simp only [chkW, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    ne_eq] at hi
  simp only [chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6,
    chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15,
    chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23,
    chkFoot_c24]
  sym_exec [bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

/-- Landing (or not) on Mario's cells. -/
def landRam (L : Bool) (ram : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  bif L && i == 0xCE then ram 0xCE &&& 0xF0
  else bif L && (i == 0x9F || i == 0x433 || i == 0x1D) then 0
  else ram i

set_option maxHeartbeats 8000000 in
/-- `ChkFootMTile` without the axe, a jumpspring, the pipe entry or the impede: Mario's cells land or stay. -/
theorem chkFoot_land (a sp : UInt8) (ram prg : UInt16 → UInt8) (i : UInt16) (hi : i ∈ bonusTCells)
    (hp : climbAt prg a = climbExt a)
    (hs : (a != 0x67 && a != 0x68) = true)
    (hn : (footGround a ram && 5 ≤ ram 4) = false) (he : ram 0x70E = 0)
    (hd : (footGround a ram && ram 4 < 5 && pipeDown ram) = false) :
    chkFoot_ram a sp ram prg i = landRam (footGround a ram && ram 4 < 5) ram i := by
  simp only [footGround, climbable, climbExt, pipeDown, bne, climbAt] at hn hs hd hp
  simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6,
      chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15,
      chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23,
      chkFoot_c24, landRam, footGround]
    sym_exec [climbable, climbExt, pipeDown, bne] at *
    all_goals
      fun_congr
      bv_decide (config := { enums := false })

set_option maxHeartbeats 8000000 in
/-- `ChkFootMTile` impeding (feet deep in a solid metatile): Mario's cells are `ImpedePlayerMove`'s with `$00` the
moving direction. -/
theorem chkFoot_impede (a sp : UInt8) (ram prg : UInt16 → UInt8) (i : UInt16) (hi : i ∈ bonusTCells)
    (hp : climbAt prg a = climbExt a)
    (hn : (footGround a ram && 5 ≤ ram 4) = true) :
    chkFoot_ram a sp ram prg i = impedeRam (ram 0x45) ram i := by
  simp only [footGround, climbable, climbExt, pipeDown, bne, climbAt] at hn hp
  simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6,
      chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15,
      chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23,
      chkFoot_c24, impedeRam, impedeInto, footGround]
    sym_exec [climbable, climbExt, pipeDown, bne] at *
    all_goals
      fun_congr
      bv_decide (config := { enums := false })

/-! ## Frames and the model's feet test -/

theorem bbTile_frame {prg r1 r : UInt16 → UInt8} (k : UInt8)
    (h : ∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → r1 i = r i) :
    bbTile prg r1 0 k = bbTile prg r 0 k := by
  have e1 : bbXPos r1 0 = bbXPos r 0 := h 0x86 (by decide) (by decide) (by decide)
  have e2 : bbYPos r1 0 = bbYPos r 0 := h 0xCE (by decide) (by decide) (by decide)
  have e3 : bbPage r1 0 = bbPage r 0 := h 0x6D (by decide) (by decide) (by decide)
  have ea : bbAddr prg r1 0 k = bbAddr prg r 0 k := by
    simp only [bbAddr, bbLo, bbRow, bbColumn, bbXSum, e1, e2, e3]
  unfold bbTile; rw [ea]
  apply h
  all_goals (unfold bbAddr; generalize bbLo prg r 0 k = a; generalize bbRow prg r 0 k = b; bv_decide)

theorem tcells_off (a : UInt16) (ha : a ∈ bonusTCells) : 8 ≤ a ∧ a ≠ 0xFE ∧ (a < 0x100 || 0x200 ≤ a) = true := by
  simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem tR_frame {r1 r : UInt16 → UInt8}
    (h : ∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → r1 i = r i) : tR r1 = tR r :=
  tR_congr fun a ha => by obtain ⟨x, y, z⟩ := tcells_off a ha; exact h a x y z

theorem tR_landRam (L : Bool) (r : UInt16 → UInt8) :
    tR (landRam L r) = bif L then { tR r with s := { (tR r).s with y := r 0xCE &&& 0xF0, vy := 0, vf := 0, st := 0 } }
      else tR r := by
  cases L <;> simp [tR, landRam]

/-- The model's feet test without a coin, the axe or the pipe entry: by the metatile `ChkFootMTile` examines. -/
theorem feetV_rom (d : Bool) (t3 : T) (l r : UInt8)
    (hnc : (coinT l || (l == 0 && coinT r)) = false) (hC5 : (bif l == 0 then r else l) ≠ 0xC5)
    (hp : ¬ (l = 0x10 ∧ r = 0x11)) :
    feetV d t3 l r =
      if ((bif l == 0 then r else l) != 0 && !climbT (bif l == 0 then r else l) && decide (t3.s.vy < 0x80) &&
          (bif l == 0 then r else l) != 0x5F && (bif l == 0 then r else l) != 0x60) = true then
        (if t3.s.y &&& 15 < 5 then some { t3 with s := { t3.s with y := t3.s.y &&& 0xF0, vy := 0, vf := 0, st := 0 } }
         else none)
      else some t3 := by
  unfold feetV
  have hpp : (d && r == 0x11 && l == 0x10) = false := by
    by_cases h1 : l = 0x10 <;> by_cases h2 : r = 0x11 <;> simp_all
  have hc : (if (coinT l || (l == 0 && coinT r)) = true then (0 : UInt8) else if (l != 0) = true then l else r) =
      (bif l == 0 then r else l) := by
    rw [if_neg (by simp [hnc])]; by_cases h : l = 0 <;> simp [h]
  simp only [hc, hpp]
  generalize (bif l == 0 then r else l) = c at *
  by_cases a1 : c = 0 <;> by_cases a2 : climbT c = true <;> by_cases a3 : t3.s.vy < 0x80 <;>
    by_cases a4 : c = 0x5F <;> by_cases a5 : c = 0x60 <;> by_cases a6 : t3.s.y &&& 15 < 5 <;>
    simp_all [-UInt8.not_le]

/-- What the routine may have written by the side check: `W1` and `ChkFootMTile`'s cells. -/
def W2 (i : UInt16) : Bool := W1 i || chkW i

/-- After the foot check, not on a coin: `ImpedePlayerMove`'s `rts` (`$DF8A`) with the model's `none` (impede), or
`DoPlayerSideCheck` (`$DD5E`) with the model's `some`. -/
def RestOut (sp : UInt8) (ram prg : UInt16 → UInt8) (d : Bool) (t3 : T) (buf : UInt16 → UInt8) (v300 : UInt8)
    (u : Plain) : Prop :=
  Frame sp prg u ∧ (∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → u.ram i = buf i) ∧
  ((u.regs.pc = 0xDF8A ∧ feetV d t3 (tileAt (bufMapOf buf) t3 3 0x20) (tileAt (bufMapOf buf) t3 0x0C 0x20) = none ∧
      tR u.ram = impede t3 t3.s.move) ∨
   (u.regs.pc = 0xDD5E ∧
      feetV d t3 (tileAt (bufMapOf buf) t3 3 0x20) (tileAt (bufMapOf buf) t3 0x0C 0x20) = some (tR u.ram) ∧
      u.ram 0xEB = 0x0E ∧ u.ram 0x300 = v300 ∧ (∀ i, W2 i = false → u.ram i = ram i)))

theorem reach_of' {stop : UInt16} {K : Nat} {s : Plain} {P : Plain → Prop} (h : P s) : Reach stop K s P :=
  fun m => ⟨K, s, by rw [Nat.add_comm], h⟩

/-- The PCs of the foot check without a coin. -/
def footPcs' (a : UInt16) : Bool :=
  (0xDCF6 ≤ a && a ≤ 0xDD5E) || a == 0xDE0E || (0xDEBD ≤ a && a ≤ 0xDEFA) || (0xDF4A ≤ a && a ≤ 0xDFB8) ||
  (0xE3B0 ≤ a && a ≤ 0xE431) || (0x9BDD ≤ a && a ≤ 0x9BF5)

set_option maxHeartbeats 8000000 in
/-- **The foot check without a coin**, from `HeadPost`: the model's feet test on the live buffer. -/
theorem l1FootRest_saved (stop : UInt16) (hstop : ∀ a : UInt16, footPcs' a = true → a ≠ stop) (sp : UInt8)
    (ram prg : UInt16 → UInt8)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode)
    (htcode : CodeAt prg 0x5F8B tileClassCode) (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hcode : CodeAt prg 0x5D1D chkFootCode) (hlcode : CodeAt prg 0x5D44 landPlyrCode)
    (hccode : CodeAt prg 0x5F96 climbTilesCode) (hicode : CodeAt prg 0x5EBD invisibleTilesCode)
    (hjcode : CodeAt prg 0x5EC4 landCalleesCode) (hpcode : CodeAt prg 0x5EEE pipeTestCode)
    (hrts : prg 0x5F4A = 0x60) (himcode : CodeAt prg 0x5F4B impedeCode)
    (hpage : ram 0x6D = 0) (h70E : ram 0x70E = 0)
    (d : Bool) (t3 : T) (buf : UInt16 → UInt8) (hcf : t3.s.y < 0xCF) (h80 : t3.s.v ≠ 0x80)
    (hnc : (coinT (tileAt (bufMapOf buf) t3 3 0x20) ||
      (tileAt (bufMapOf buf) t3 3 0x20 == 0 && coinT (tileAt (bufMapOf buf) t3 0x0C 0x20))) = false)
    (hC5 : (bif tileAt (bufMapOf buf) t3 3 0x20 == 0 then tileAt (bufMapOf buf) t3 0x0C 0x20
      else tileAt (bufMapOf buf) t3 3 0x20) ≠ 0xC5)
    (h67 : (bif tileAt (bufMapOf buf) t3 3 0x20 == 0 then tileAt (bufMapOf buf) t3 0x0C 0x20
      else tileAt (bufMapOf buf) t3 3 0x20) ≠ 0x67)
    (h68 : (bif tileAt (bufMapOf buf) t3 3 0x20 == 0 then tileAt (bufMapOf buf) t3 0x0C 0x20
      else tileAt (bufMapOf buf) t3 3 0x20) ≠ 0x68)
    (hpp : ¬ (tileAt (bufMapOf buf) t3 3 0x20 = 0x10 ∧ tileAt (bufMapOf buf) t3 0x0C 0x20 = 0x11))
    (u : Plain) (hP : HeadPost sp ram prg t3 buf u) (eng : Bool := false) :
    Reach stop (100 + (100 + 80)) u (fun v => RestOut sp ram prg d t3 buf (u.ram 0x300) v ∧ CallerAt sp u.ram v.ram eng) := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, r, prg', cyc, bad⟩ := u
  obtain ⟨⟨hb, hpr, hs, hI⟩, hpc, hT, heb, hbuf, hfr⟩ := hP
  dsimp only at hb hpr hs hI hpc hT heb hbuf hfr
  subst hb hpc
  subst s prg'
  have hr6D : r 0x6D = 0 := by rw [hfr _ (by decide)]; exact hpage
  have hr70E : r 0x70E = 0 := by rw [hfr _ (by decide)]; exact h70E
  have hrcf : r 0xCE < 0xCF := by
    have : (tR r).s.y = r 0xCE := rfl
    rw [← this, hT]; exact hcf
  have hm : bufMapOf r = bufMapOf buf := bufMapOf_congr (fun i h1 h2 => hbuf i h1 h2)
  obtain ⟨hL, hR, -, -⟩ := foot_tileAt hacode hbcode r hr6D heb hrcf
  rw [hm, hT] at hL hR
  -- the model's tiles as the ROM's
  rw [← hL, ← hR] at hnc hC5 h67 h68 hpp
  unfold RestOut
  rw [← hL, ← hR]
  have htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := hccode; simp only [CodeAt, climbTilesCode, UInt16.reduceAdd] at h; simp [h]
  have hst : ∀ a : UInt16, footPcs' a = true → a ≠ stop := hstop
  have hfcl : coinTile (bbTile prg r 0 (r 0xEB + 1)) = false := by
    have : coinT (fL prg r) = false := by revert hnc; simp; intro h _; exact h
    exact this
  -- the left foot
  refine Reach.trans (fun m => footA_saved (eng := eng) stop (fun a h => hst a (by revert h; unfold footPcs'; bv_decide)) m a x y sp p r
    prg cyc hfcode htcode hbcode hbacode hI (by rw [heb]; decide) hrcf hfcl) ?_
  rintro ⟨⟨pc1, a1, x1, y1, s1, p1⟩, r1, prg1, cyc1, bad1⟩ ⟨⟨⟨hb1, hpr1, hs1, hI1, hpc1, ha1, hy1⟩, hfr1⟩, saved1⟩
  dsimp only at hb1 hpr1 hs1 hI1 hpc1 ha1 hy1 hfr1
  subst hb1 hpc1 ha1 hy1
  subst s1 prg1
  have hk1 : r 0xEB + 1 + 1 = r 0xEB + 2 := by rw [heb]; rfl
  have hRt : bbTile prg r1 0 (r 0xEB + 1 + 1) = fR prg r := by rw [bbTile_frame _ hfr1, hk1]; rfl
  have hcB : (bbTile prg r 0 (r 0xEB + 1) == 0 && coinTile (bbTile prg r1 0 (r 0xEB + 1 + 1))) = false := by
    rw [hRt]
    have : (fL prg r == 0 && coinT (fR prg r)) = false := by
      revert hnc; simp
    exact this
  -- the right foot
  refine Reach.trans (fun m => footB_saved (eng := eng) stop (fun a h => hst a (by revert h; unfold footPcs'; bv_decide)) m _ x1 _ sp p1
    r1 prg cyc1 hfcode htcode hbcode hbacode hI1 (by rw [heb]; decide) hcB) ?_
  rintro ⟨⟨pc2, a2, x2, y2, s2, p2⟩, r2, prg2, cyc2, bad2⟩ ⟨⟨⟨hb2, hpr2, hs2, hI2, hpc2, ha2⟩, h0, h1, h4, hfr2⟩, saved2⟩
  dsimp only at hb2 hpr2 hs2 hI2 hpc2 ha2 h0 h1 h4 hfr2
  subst hb2
  subst s2 prg2
  rw [hRt] at hpc2 ha2 h0
  rw [show bbTile prg r 0 (r 0xEB + 1) = fL prg r from rfl] at hpc2 ha2 h1
  have hfr12 : ∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true → r2 i = r i := fun i a b c => by
    rw [hfr2 i a b c, hfr1 i a b c]
  have hT2 : tR r2 = t3 := by rw [tR_frame hfr12, hT]
  have hrw2 : ∀ i, W2 i = false → r2 i = r i := fun i hi => by
    simp only [W2, W1, chkW, Bool.or_eq_false_iff] at hi
    apply hfr12
    all_goals (revert hi; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
      Bool.or_eq_false_iff]; bv_decide)
  have hbuf2 : ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → r2 i = buf i := fun i a b => by
    rw [hfr12 i (by revert a; bv_decide) (by revert a; bv_decide) (by revert a b; bv_decide)]; exact hbuf i a b
  have hfeet := feetV_rom d t3 (fL prg r) (fR prg r) hnc hC5 hpp
  by_cases hz : (fL prg r != 0 || fR prg r != 0) = true
  · -- `ChkFootMTile`
    rw [hz] at hpc2; simp only [Bool.cond_true] at hpc2
    subst hpc2
    have ha2' := ha2 hz
    subst ha2'
    generalize hc : (bif fL prg r == 0 then fR prg r else fL prg r) = c at *
    have hc0 : c ≠ 0 := by
      rw [← hc]; revert hz; by_cases h : fL prg r = 0 <;> simp [h]
    have h9F : r2 0x9F = t3.s.vy := by rw [← hT2]; rfl
    have hr24 : r2 4 = t3.s.y &&& 0x0F := by rw [h4, hfr1 0xCE (by decide) (by decide) (by decide), ← hT]; rfl
    have h70E2 : r2 0x70E = 0 := by rw [hfr12 _ (by decide) (by decide) (by decide)]; exact hr70E
    have hfg : footGround c r2 = (c != 0 && !climbT c && decide (t3.s.vy < 0x80) && c != 0x5F && c != 0x60) := by
      have e1 : (c != 0xC5) = true := by simpa using hC5
      have e2 : (c != 0) = true := by simpa using hc0
      simp only [footGround, climbable_eq, h9F, h70E2, e1, e2, Bool.true_and, Bool.and_true, beq_self_eq_true,
        Bool.and_assoc]
    have hax : footAxe c r2 = false := by simp [footAxe, hC5]
    have hpd : pipeDown r2 = false := by
      simp only [pipeDown, h0, h1, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases e1 : fR prg r = 0x11 <;> by_cases e2 : fL prg r = 0x10 <;> simp_all
    have hs3 := chkFoot_stack_class c sp r2 prg htbl
    rw [hpd, Bool.and_false, Bool.cond_false] at hs3
    have hclimb := climbAt_eq hccode c
    intro m
    obtain ⟨j, p', e, hp'⟩ := chkFoot_call stop (fun a h => hst a (by revert h; unfold footPcs'; bv_decide)) m c x2 y2 sp
      p2 r2 prg cyc2 false hcode hlcode hccode hicode hjcode hpcode hrts himcode hI2
    refine ⟨j, _, e, ⟨⟨Smb.Sim.Bgc.chkFoot_bad_eq _ _, rfl, hs3, hp'⟩, ?_⟩, (saved1.trans saved2).trans (chkFoot_caller c sp r2 prg)⟩
    rw [hax, hpd]
    simp only [Bool.cond_false, Bool.and_false]
    refine ⟨fun i a b => (by (try dsimp only); rw [chkFoot_keep c sp r2 prg i (by simp only [chkW]; revert a b; bv_decide)]; exact hbuf2 i a b), ?_⟩
    rw [hfeet]
    by_cases hg : (footGround c r2 && 5 ≤ r2 4) = true
    · -- impeded
      left
      rw [hg]; simp only [Bool.cond_true]
      refine ⟨by first | rfl | trivial, ?_, ?_⟩
      · rw [hfg] at hg
        simp only [Bool.and_eq_true] at hg
        rw [if_pos (by rw [hfg] at *; simpa using hg.1)]
        rw [if_neg]; rw [hr24] at hg; revert hg; bv_decide
      · (try dsimp only)
        rw [tR_congr (fun a ha => chkFoot_impede c sp r2 prg a ha hclimb hg),
          tR_impedeRam r2 _ (by rw [← hT2] at h80; exact h80), hT2,
          show r2 0x45 = t3.s.move by rw [← hT2]; rfl]
    · right
      simp only [Bool.not_eq_true] at hg
      rw [hg]; simp only [Bool.cond_false]
      refine ⟨by first | rfl | trivial, ?_, ?_, ?_, fun i hi => ?_⟩
      · (try dsimp only)
        rw [tR_congr (fun a ha => chkFoot_land c sp r2 prg a ha hclimb (by simp [h67, h68])
          hg h70E2 (by rw [hpd]; simp)), tR_landRam, hT2]
        by_cases hgg : (footGround c r2 && r2 4 < 5) = true
        · rw [hgg]; simp only [Bool.cond_true]
          rw [hfg] at hgg; simp only [Bool.and_eq_true] at hgg
          rw [if_pos (by simpa using hgg.1), if_pos (by rw [hr24] at hgg; exact of_decide_eq_true hgg.2)]
          rw [← hT2]; rfl
        · simp only [Bool.not_eq_true] at hgg
          rw [hgg]; simp only [Bool.cond_false]
          by_cases hg1 : footGround c r2 = true
          · exfalso
            have h5 : 5 ≤ r2 4 := by simpa [hg1] using hgg
            simp [hg1, h5] at hg
          · rw [if_neg (by rw [← hfg]; exact hg1)]
      · (try dsimp only); rw [chkFoot_keep c sp r2 prg _ (by decide), hfr12 _ (by decide) (by decide) (by decide)]; exact heb
      · (try dsimp only); rw [chkFoot_keep c sp r2 prg _ (by decide), hfr12 _ (by decide) (by decide) (by decide)]
      · (try dsimp only)
        simp only [W2, Bool.or_eq_false_iff] at hi
        rw [chkFoot_keep c sp r2 prg i hi.2, hfr12 i ?_ ?_ ?_]
        · exact hfr i hi.1
        all_goals (have h := hi.1; revert h; simp only [W1, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
          decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]; bv_decide)
  · -- nothing underfoot
    simp only [Bool.not_eq_true] at hz
    rw [hz] at hpc2; simp only [Bool.cond_false] at hpc2
    subst hpc2
    refine reach_of' ⟨⟨⟨rfl, rfl, rfl, hI2⟩, hbuf2, Or.inr ⟨rfl, ?_, ?_, ?_, fun i hi => ?_⟩⟩, saved1.trans saved2⟩
    · (try dsimp only); rw [hfeet, hT2]
      have h0' : (bif fL prg r == 0 then fR prg r else fL prg r) = 0 := by
        revert hz; by_cases h : fL prg r = 0 <;> simp [h]
      rw [h0']; simp
    · (try dsimp only); rw [hfr12 _ (by decide) (by decide) (by decide)]; exact heb
    · (try dsimp only); rw [hfr12 _ (by decide) (by decide) (by decide)]
    · (try dsimp only); rw [hrw2 i hi]; exact hfr i (by simp only [W2, Bool.or_eq_false_iff] at hi; exact hi.1)

/-- The foot coin's cell: the left foot's if its metatile is a coin, else the right's. -/
def footCell (t3 : T) (m : Map) : UInt16 :=
  bif coinT (tileAt m t3 3 0x20) then cellAddr ((t3.pixel + 3) / 16) (rowN t3.s.y 0x20 / 16)
  else cellAddr ((t3.pixel + 0x0C) / 16) (rowN t3.s.y 0x20 / 16)

/-- After a foot coin: `GiveOneCoin`'s `rts`, `tR` the head check's result, the foot coin's cell 0. -/
def FootCoinOut (sp : UInt8) (prg : UInt16 → UInt8) (t3 : T) (buf : UInt16 → UInt8) (u : Plain) : Prop :=
  Frame sp prg u ∧ u.regs.pc = 0xBC48 ∧ tR u.ram = t3 ∧ u.ram (footCell t3 (bufMapOf buf)) = 0 ∧
  ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → i ≠ footCell t3 (bufMapOf buf) → u.ram i = buf i

set_option maxHeartbeats 8000000 in
/-- **A foot coin**, from `HeadPost`: `HandleCoinMetatile` takes it and the routine ends with `tR` unchanged. -/
theorem l1FootCoin_saved (stop : UInt16) (hstop : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop) (sp : UInt8)
    (ram prg : UInt16 → UInt8)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode)
    (htcode : CodeAt prg 0x5F8B tileClassCode) (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hawcode : CodeAt prg 0x5D1A awardCode)
    (hhc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
    (hpb : CodeAt prg 0x0A97 pbCode)
    (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
    (hdig : CodeAt prg 0x0F68 FlagPost.digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ sp)
    (hpage : ram 0x6D = 0) (hcp : ram 0x753 = 0)
    (t3 : T) (buf : UInt16 → UInt8) (hcf : t3.s.y < 0xCF)
    (hc : (coinT (tileAt (bufMapOf buf) t3 3 0x20) ||
      (tileAt (bufMapOf buf) t3 3 0x20 == 0 && coinT (tileAt (bufMapOf buf) t3 0x0C 0x20))) = true)
    (u : Plain) (hP : HeadPost sp ram prg t3 buf u) (hv : u.ram 0x300 ≤ 0xE0) (eng : Bool := false) :
    Reach stop (200 + (2 + 568)) u (fun v => FootCoinOut sp prg t3 buf v ∧ CallerAt sp u.ram v.ram eng) := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, r, prg', cyc, bad⟩ := u
  obtain ⟨⟨hb, hpr, hs, hI⟩, hpc, hT, heb, hbuf, hfr⟩ := hP
  dsimp only at hb hpr hs hI hpc hT heb hbuf hfr hv
  subst hb hpc
  subst s prg'
  have hr6D : r 0x6D = 0 := by rw [hfr _ (by decide)]; exact hpage
  have hrcf : r 0xCE < 0xCF := by
    have : (tR r).s.y = r 0xCE := rfl
    rw [← this, hT]; exact hcf
  have hm : bufMapOf r = bufMapOf buf := bufMapOf_congr (fun i h1 h2 => hbuf i h1 h2)
  obtain ⟨hL, hR, hcL, hcR⟩ := foot_tileAt hacode hbcode r hr6D heb hrcf
  rw [hm, hT] at hL hR
  rw [← hL, ← hR] at hc
  have hst : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop := hstop
  have hhere : footCoinHere prg r = true := by
    show (decide (r 0xCE < 0xCF) && (coinT (fL prg r) || (fL prg r == 0 && coinT (fR prg r)))) = true
    simp only [hrcf, decide_true, Bool.true_and]; exact hc
  refine Reach.trans (fun m => footCoin_base_saved (eng := eng) stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m a x y
    sp p r prg cyc hfcode htcode hbcode hbacode hI (by rw [heb]; decide) hhere) ?_
  rintro ⟨⟨pc1, a', x', y', s', p'⟩, ram1, prg', cyc', bad'⟩ ⟨⟨⟨hb, hpr, hs, hI', hpc, h2, h6, h7⟩, hR1⟩, saved1⟩
  dsimp only at hb hpr hs hI' hpc h2 h6 h7 hR1
  subst hb hpc
  subst prg' s'
  refine Reach.trans (fun m => award_base stop (fun a h => hst a (by revert h; unfold headCoinPcs hcPcs gocPcs; bv_decide))
    m _ _ _ sp p' _ prg _ hawcode hI') ?_
  rintro _ rfl
  have hpx : t3.pixel = (r 0x86).toNat := by rw [← hT]; exact tR_pixel r hr6D
  have hy : t3.s.y = r 0xCE := by rw [← hT]; rfl
  have hcell : bbAddr prg r 0 (footK prg r) = footCell t3 (bufMapOf buf) := by
    unfold footK footCell
    rw [← hL, hpx]; simp only [rowN, hy]
    have e1 : r 0xEB + 1 = 0x0F := by rw [heb]; rfl
    have e2 : r 0xEB + 2 = 0x10 := by rw [heb]; rfl
    show bbAddr prg r 0 (bif coinTile (fL prg r) then r 0xEB + 1 else r 0xEB + 2) = _
    rw [e1, e2, show coinTile (fL prg r) = coinT (fL prg r) from rfl]
    cases coinT (fL prg r)
    · simp only [Bool.cond_false]; rw [← bbAddr_lt, hcR]
    · simp only [Bool.cond_true]; rw [← bbAddr_lt, hcL]
  have hin : inBuf (footCell t3 (bufMapOf buf)) = true := by
    have hr : rowN t3.s.y 0x20 / 16 < 13 := by
      have := row_foot _ hcf; simp only [rowN]; omega
    unfold footCell
    cases coinT (tileAt (bufMapOf buf) t3 3 0x20)
    all_goals
      simp only [Bool.cond_false, Bool.cond_true, inBuf, Bool.and_eq_true, decide_eq_true_eq]
      exact cellAddr_in _ _ hr
  have herA : erAddr ram1 = footCell t3 (bufMapOf buf) := by
    rw [← hcell]; unfold erAddr bbAddr; rw [h2, h6, h7]; rfl
  have hv1 : ram1 0x300 ≤ 0xE0 := by rw [hR1 0x300 (by decide) (by decide) (by decide)]; exact hv
  have hcp1 : ram1 0x753 = 0 := by
    rw [hR1 0x753 (by decide) (by decide) (by decide), hfr _ (by decide)]; exact hcp
  refine (handleCoin stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) sp ram1 prg hhc her hrc
    hpb hgoc hout hpro hdig hera hsp hv1 hcp1 (by rw [herA]; exact hin) _ _ _ p' _ hI').imp ?_
  intro u hu
  have saved : CallerAt sp ram1 u.ram eng := by
    rintro rfl
    exact coin_caller_kept (by rw [herA]; exact hin) hu
  refine ⟨?_, saved1.trans saved⟩
  obtain ⟨hz, hT', hB⟩ := handleCoin_cells (by rw [herA]; exact hin) hu
  obtain ⟨hf, hpc, -⟩ := hu
  rw [herA] at hz hB
  refine ⟨hf, hpc, ?_, hz, fun i h1 h2 hn => ?_⟩
  · rw [tR_congr hT', tR_frame hR1, hT]
  · rw [hB i (by simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩) hn,
      hR1 i (by revert h1; bv_decide) (by revert h1; bv_decide) (by revert h1 h2; bv_decide)]
    exact hbuf i h1 h2

end Smb.Model.Game.BonusFoot
