import Smb.Model.Game.BonusFootReturn
import Smb.Model.Game.BonusFootCall
import Smb.Routine.BonusSideBG

/-! Adapted from old BonusL1Side and BonusMapKeep. Only the small-player pickup paths are imported. -/
namespace Smb.Model.Game.BonusFoot
open Smb Smb.Routine Smb.Symbolic Smb.Movement Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
open Smb.Routine.BonusSideBG
export Smb.Routine.BonusMapKeep (sideV act sides sideHit_C2 sideHit_C3)

theorem sideV_small (t : T) (c : UInt8) (hy : t.s.y < 0xCF) :
    sideV t c = if t.s.y < 8 ∨ c = 0 then none else some c := by
  unfold sideV
  have h1 : ¬ (t.s.y ≥ 0xD0) := by revert hy; bv_decide
  have h2 : ¬ (t.s.y ≥ 0xE4) := by revert hy; bv_decide
  by_cases a1 : t.s.y < 0x20 <;> by_cases a2 : t.s.y < 8 <;> by_cases a3 : c = 0 <;> by_cases a4 : c = 0x1C <;>
    by_cases a5 : c = 0x6B <;> by_cases a6 : climbT c = true <;> simp_all [-UInt8.not_le] <;>
    (try (revert a1 a2; bv_decide))

/-- The tile and side `sides` acts on. -/
def sideAct (t : T) (L R : UInt8) : Option (UInt8 × UInt8) :=
  if t.s.y < 8 then none else if L ≠ 0 then some (L, 2) else if R ≠ 0 then some (R, 1) else none

theorem sides_small (t : T) (L R : UInt8) (hy : t.s.y < 0xCF) :
    sides t L R = match sideAct t L R with | none => t | some (c, d) => sideHit t c d := by
  unfold sides act sideAct
  rw [sideV_small t L hy, sideV_small t R hy]
  by_cases a1 : t.s.y < 8 <;> by_cases a2 : L = 0 <;> by_cases a3 : R = 0 <;> simp_all [-UInt8.not_lt]

/-- The side pipe's condition in the model. -/
def pipeCond (t : T) (c : UInt8) : Prop := t.s.st = 0 ∧ t.s.face = 1 ∧ (c = 0x6C ∨ c = 0x1F)

/-! ## The ROM's probes -/

set_option maxRecDepth 100000 in
theorem row_side' : ∀ n, n < 256 → 8 ≤ n → n < 0xCF → rowNat n 0x18 < 0xD0 := by decide

theorem row_side (y : UInt8) (h1 : 8 ≤ y) (h2 : y < 0xCF) : rowNat y.toNat 0x18 < 0xD0 :=
  row_side' y.toNat (UInt8.toNat_lt y) (by have := UInt8.le_iff_toNat_le.mp h1; simpa using this) (by have := UInt8.lt_iff_toNat_lt.mp h2; simpa using this)

/-- The side probes' metatiles and cells. -/
theorem side_tileAt {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (R : UInt16 → UInt8) (hpage : R 0x6D = 0) (heb : R 0xEB = 0x0E)
    (h8 : 8 ≤ R 0xCE) (hcf : R 0xCE < 0xCF) :
    sideTile prg R 3 = tileAt (bufMapOf R) (tR R) 2 0x18 ∧ sideTile prg R 4 = tileAt (bufMapOf R) (tR R) 2 0x18 ∧
    sideTile prg R 5 = tileAt (bufMapOf R) (tR R) 0x0D 0x18 ∧
    sideTile prg R 6 = tileAt (bufMapOf R) (tR R) 0x0D 0x18 ∧
    bbAddr prg R 0 (R 0xEB + 3) = cellAddr (((R 0x86).toNat + 2) / 16) (rowNat (R 0xCE).toNat 0x18 / 16) ∧
    bbAddr prg R 0 (R 0xEB + 4) = cellAddr (((R 0x86).toNat + 2) / 16) (rowNat (R 0xCE).toNat 0x18 / 16) ∧
    bbAddr prg R 0 (R 0xEB + 5) = cellAddr (((R 0x86).toNat + 0x0D) / 16) (rowNat (R 0xCE).toNat 0x18 / 16) ∧
    bbAddr prg R 0 (R 0xEB + 6) = cellAddr (((R 0x86).toNat + 0x0D) / 16) (rowNat (R 0xCE).toNat 0x18 / 16) := by
  obtain ⟨-, -, -, -, -, -, -, x3, y3, x4, y4, x5, y5, x6, y6⟩ := small_adders hacode hbcode
  have hr : rowNat (R 0xCE).toNat 0x18 < 0xD0 := row_side _ h8 hcf
  have e3 : R 0xEB + 3 = 0x11 := by rw [heb]; rfl
  have e4 : R 0xEB + 4 = 0x12 := by rw [heb]; rfl
  have e5 : R 0xEB + 5 = 0x13 := by rw [heb]; rfl
  have e6 : R 0xEB + 6 = 0x14 := by rw [heb]; rfl
  simp only [Smb.Routine.sideTile, e3, e4, e5, e6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [probe_tile prg R _ (tR R) (tR_pixel R hpage) rfl hpage (by rw [x3]; decide) (by rw [y3]; decide)
      (by rw [y3]; exact hr), x3, y3]; rfl
  · rw [probe_tile prg R _ (tR R) (tR_pixel R hpage) rfl hpage (by rw [x4]; decide) (by rw [y4]; decide)
      (by rw [y4]; exact hr), x4, y4]; rfl
  · rw [probe_tile prg R _ (tR R) (tR_pixel R hpage) rfl hpage (by rw [x5]; decide) (by rw [y5]; decide)
      (by rw [y5]; exact hr), x5, y5]; rfl
  · rw [probe_tile prg R _ (tR R) (tR_pixel R hpage) rfl hpage (by rw [x6]; decide) (by rw [y6]; decide)
      (by rw [y6]; exact hr), x6, y6]; rfl
  · have := (bbAddr_cellAddr prg R 0x11 hpage (by rw [x3]; decide) (by rw [y3]; decide) (by rw [y3]; exact hr)).1
    rw [x3, y3, bbAddr_lt] at this; exact this
  · have := (bbAddr_cellAddr prg R 0x12 hpage (by rw [x4]; decide) (by rw [y4]; decide) (by rw [y4]; exact hr)).1
    rw [x4, y4, bbAddr_lt] at this; exact this
  · have := (bbAddr_cellAddr prg R 0x13 hpage (by rw [x5]; decide) (by rw [y5]; decide) (by rw [y5]; exact hr)).1
    rw [x5, y5, bbAddr_lt] at this; exact this
  · have := (bbAddr_cellAddr prg R 0x14 hpage (by rw [x6]; decide) (by rw [y6]; decide) (by rw [y6]; exact hr)).1
    rw [x6, y6, bbAddr_lt] at this; exact this

/-- The probe the ROM stops at, when both of a side's probes read the same tile. -/
theorem shp_small (h L Rt : UInt8) (hh : h < 0xCF) :
    (shpF h (upperHit L) L (upperHit Rt) Rt = 0 → h < 8 ∨ (L = 0 ∧ Rt = 0)) ∧
    (shpF h (upperHit L) L (upperHit Rt) Rt ≠ 0 → 8 ≤ h ∧
      ((L ≠ 0 ∧ (shpF h (upperHit L) L (upperHit Rt) Rt = 3 ∨ shpF h (upperHit L) L (upperHit Rt) Rt = 4)) ∨
       (L = 0 ∧ Rt ≠ 0 ∧ (shpF h (upperHit L) L (upperHit Rt) Rt = 5 ∨
          shpF h (upperHit L) L (upperHit Rt) Rt = 6)))) := by
  simp only [shpF, upperHit, climbable, climbExt, bne]
  constructor <;> intro hk <;> revert hk hh <;> bv_decide

/-! ## At `DoPlayerSideCheck` -/

/-- The foot check's side exit (`RestOut`'s second case). -/
def SidePre (sp : UInt8) (ram prg : UInt16 → UInt8) (t4 : T) (buf : UInt16 → UInt8) (u : Plain) : Prop :=
  Frame sp prg u ∧ u.regs.pc = 0xDD5E ∧ tR u.ram = t4 ∧ u.ram 0xEB = 0x0E ∧
  (∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → u.ram i = buf i) ∧ (∀ i, W2 i = false → u.ram i = ram i)

/-- The side scan's facts for small Mario: where it stops, in the model's terms. -/
theorem scan_model {prg : UInt16 → UInt8} (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (R : UInt16 → UInt8) (hpage : R 0x6D = 0) (heb : R 0xEB = 0x0E)
    (hcf : R 0xCE < 0xCF) :
    (sideHitProbe prg R = 0 → sideAct (tR R) (tileAt (bufMapOf R) (tR R) 2 0x18)
        (tileAt (bufMapOf R) (tR R) 0x0D 0x18) = none) ∧
    (sideHitProbe prg R ≠ 0 → sideAct (tR R) (tileAt (bufMapOf R) (tR R) 2 0x18)
        (tileAt (bufMapOf R) (tR R) 0x0D 0x18) = some (sideTile prg R (sideHitProbe prg R), sideOf prg R) ∧
      bbAddr prg R 0 (R 0xEB + sideHitProbe prg R) =
        (if tileAt (bufMapOf R) (tR R) 2 0x18 ≠ 0 then
          cellAddr (((R 0x86).toNat + 2) / 16) (rowNat (R 0xCE).toNat 0x18 / 16)
        else cellAddr (((R 0x86).toNat + 0x0D) / 16) (rowNat (R 0xCE).toNat 0x18 / 16))) := by
  by_cases h8 : R 0xCE < 8
  · have hk0 : sideHitProbe prg R = 0 := by
      simp only [shp_def, shpF, bne]; revert h8; bv_decide
    have hy8 : (tR R).s.y < 8 := h8
    exact ⟨fun _ => by simp [sideAct, hy8], fun h => absurd hk0 h⟩
  obtain ⟨t3, t4, t5, t6, a3, a4, a5, a6⟩ := side_tileAt hacode hbcode R hpage heb (UInt8.not_lt.mp h8) hcf
  have hL : sideTile prg R 4 = sideTile prg R 3 := by rw [t3, t4]
  have hR : sideTile prg R 6 = sideTile prg R 5 := by rw [t5, t6]
  have hk : sideHitProbe prg R = shpF (R 0xCE) (upperHit (sideTile prg R 3)) (sideTile prg R 3)
      (upperHit (sideTile prg R 5)) (sideTile prg R 5) := by rw [shp_def, hL, hR]
  obtain ⟨h0, h1⟩ := shp_small (R 0xCE) (sideTile prg R 3) (sideTile prg R 5) hcf
  rw [← hk] at h0 h1
  have hy : (tR R).s.y = R 0xCE := rfl
  rw [← t3, ← t5]
  clear t3 t4 t5 t6
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · unfold sideAct
    rcases h0 hz with h | ⟨a, b⟩
    · simp [hy, h]
    · simp [a, b]
  · obtain ⟨-, hc⟩ := h1 hz
    have hn8 : ¬ ((tR R).s.y < 8) := h8
    unfold sideAct sideOf
    rcases hc with ⟨hL0, e | e⟩ | ⟨hL0, hR0, e | e⟩
    · rw [e]; simp [hn8, hL0, a3]
    · rw [e]; simp [hn8, hL0, a4, hL]
    · rw [e]; simp [hn8, hL0, hR0, a5]
    · rw [e]; simp [hn8, hL0, hR0, a6, hR]

/-! ## The exits -/

theorem tcells_side (sp : UInt8) (a : UInt16) (ha : a ∈ bonusTCells) : sideScratch sp a = false := by
  simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [sideScratch, stackAt]
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> bv_decide

theorem tR_csmRam (c sp : UInt8) (r : UInt16 → UInt8) :
    tR (csmRam c sp r) = bif !hiddenBlock c && !climbable c && !springBusy c r then tR (impedeRam (r 0) r)
      else tR r := by
  have hs : ∀ a ∈ bonusTCells, (a == stackAt sp 0) = false ∧ (a == stackAt sp 0xFF) = false ∧
      (a == stackAt sp 0xFE) = false ∧ (a == stackAt sp 0xFD) = false := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := tcells_off a ha
    simp only [stackAt]; revert h1 h2 h3; bv_decide
  cases h : (!hiddenBlock c && !climbable c && !springBusy c r)
  · simp only [cond_false]
    apply tR_congr; intro a ha
    obtain ⟨e0, e1, e2, e3⟩ := hs a ha
    simp only [csmRam, h, e0, e1, e2, e3, cond_false, Bool.and_false]
  · simp only [cond_true]
    apply tR_congr; intro a ha
    obtain ⟨e0, e1, e2, e3⟩ := hs a ha
    simp only [csmRam, h, e0, e1, e2, e3, cond_false, cond_true, Bool.and_false]

/-- The side exits' PCs. -/
def sidePcs' (a : UInt16) : Bool :=
  scanPcs a || (0xDD9C ≤ a && a ≤ 0xDE02) || (0xDEBD ≤ a && a ≤ 0xDEC3) || (0xDEDD ≤ a && a ≤ 0xDEE7) ||
  (0xDF4B ≤ a && a ≤ 0xDFB8) || hcPcs a

/-- The side cell the acting tile is at. -/
def sideCell (t : T) (m : Map) : UInt16 :=
  if tileAt m t 2 0x18 ≠ 0 then cellAddr ((t.pixel + 2) / 16) (rowN t.s.y 0x18 / 16)
  else cellAddr ((t.pixel + 0x0D) / 16) (rowN t.s.y 0x18 / 16)

private theorem caller_sideScratch {engine : Bool} (i : UInt16) (hi : callerByte i engine = true) : sideScratch 0xF5 i = false := by
  simp only [callerByte, sideScratch, stackAt] at *
  bv_decide

private theorem caller_csm {engine : Bool} (c sp : UInt8) (r : UInt16 → UInt8) : CallerAt sp r (csmRam c sp r) engine := by
  rintro rfl i hi
  simp only [callerByte, csmRam, impedeRam, stackAt] at *
  bv_decide (config := {enums := false})

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, sidePcs' a = true → a ≠ stop) (sp : UInt8) (ram prg : UInt16 → UInt8)
  (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
  (hacode : CodeAt prg 0x63AD adderCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (h3code : CodeAt prg 0x5EBD chkInvisibleCode) (h4code : CodeAt prg 0x5EDD chkJumpspringCode)
  (t4 : T) (buf : UInt16 → UInt8) (hcf : t4.s.y < 0xCF) (hpos : t4.pos >>> 16 = 0)
  (u : Plain) (hP : SidePre sp ram prg t4 buf u)
include hstop h1code htcode hacode hbcode hgcode h3code h4code hcf hpos hP

/-- The scan from `SidePre`, with the model's view of where it stops. -/
theorem sideStart :
    Reach stop (6 + (8 + (100 + (100 + (8 + (100 + 100)))))) u (fun v => Fin sp u.ram prg v ∧
      (sideHitProbe prg u.ram = 0 → sideAct t4 (tileAt (bufMapOf buf) t4 2 0x18)
        (tileAt (bufMapOf buf) t4 0x0D 0x18) = none) ∧
      (sideHitProbe prg u.ram ≠ 0 → sideAct t4 (tileAt (bufMapOf buf) t4 2 0x18)
        (tileAt (bufMapOf buf) t4 0x0D 0x18) =
          some (sideTile prg u.ram (sideHitProbe prg u.ram), sideOf prg u.ram) ∧
        bbAddr prg u.ram 0 (u.ram 0xEB + sideHitProbe prg u.ram) = sideCell t4 (bufMapOf buf))) := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, r, prg', cyc, bad⟩ := u
  obtain ⟨⟨hb, hpr, hs, hI⟩, hpc, hT, heb, hbuf, -⟩ := hP
  dsimp only at hb hpr hs hI hpc hT heb hbuf ⊢
  subst hb hpc
  subst s prg'
  have hr6D : r 0x6D = 0 := by
    have : (tR r).pos >>> 16 = 0 := by rw [hT]; exact hpos
    simp only [tR] at this; revert this; bv_decide
  have hrcf : r 0xCE < 0xCF := by
    have : (tR r).s.y = r 0xCE := rfl
    rw [← this, hT]; exact hcf
  have hm : bufMapOf r = bufMapOf buf := bufMapOf_congr (fun i h1 h2 => hbuf i h1 h2)
  obtain ⟨hz, hnz⟩ := scan_model hacode hbcode r hr6D heb hrcf
  rw [hm, hT] at hz hnz
  have hst : ∀ a : UInt16, sidePcs' a = true → a ≠ stop := hstop
  refine (sideScan stop (fun a h => hst a (by revert h; unfold sidePcs'; intro h; simp [h])) sp r prg h1code htcode
    hbcode hgcode (by rw [heb]; decide) a x y p cyc hI).imp ?_
  intro v hv
  refine ⟨hv, hz, fun h => ⟨(hnz h).1, ?_⟩⟩
  rw [(hnz h).2]
  have hpx : t4.pixel = (r 0x86).toNat := by rw [← hT]; exact tR_pixel r hr6D
  have hy : t4.s.y = r 0xCE := by rw [← hT]; rfl
  unfold sideCell; rw [hpx]; simp only [rowN, hy]

end

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, sidePcs' a = true → a ≠ stop) (sp : UInt8) (ram prg : UInt16 → UInt8)
  (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
  (hacode : CodeAt prg 0x63AD adderCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (h3code : CodeAt prg 0x5EBD chkInvisibleCode) (h4code : CodeAt prg 0x5EDD chkJumpspringCode)
  (t4 : T) (buf : UInt16 → UInt8) (hcf : t4.s.y < 0xCF) (hpos : t4.pos >>> 16 = 0)
  (u : Plain) (hP : SidePre sp ram prg t4 buf u)
include hstop h1code htcode hacode hbcode hgcode h3code h4code hcf hpos hP

set_option maxHeartbeats 8000000 in
/-- **A side coin**: `HandleCoinMetatile` takes it; `tR` is `t4` (the model's `sides` at a coin) and the coin's cell 0. -/
theorem l1SideCoin_saved
    (hhcc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
    (hpb : CodeAt prg 0x0A97 pbCode)
    (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
    (hdig : CodeAt prg 0x0F68 FlagPost.digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ sp)
    (hv : u.ram 0x300 ≤ 0xE0) (hcp : ram 0x753 = 0)
    (c d : UInt8) (hact : sideAct t4 (tileAt (bufMapOf buf) t4 2 0x18) (tileAt (bufMapOf buf) t4 0x0D 0x18) = some (c, d))
    (hcn : coinT c = true) (eng : Bool := false) :
    Reach stop ((6 + (8 + (100 + (100 + (8 + (100 + 100)))))) + (40 + 568)) u (fun v => CallerAt sp u.ram v.ram eng ∧ Frame sp prg v ∧
      v.regs.pc = 0xBC48 ∧
      tR v.ram = sides t4 (tileAt (bufMapOf buf) t4 2 0x18) (tileAt (bufMapOf buf) t4 0x0D 0x18) ∧
      v.ram (sideCell t4 (bufMapOf buf)) = 0 ∧
      ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → i ≠ sideCell t4 (bufMapOf buf) → v.ram i = buf i) := by
  have hact0 := hact
  have hT : tR u.ram = t4 := hP.2.2.1
  have hbuf := hP.2.2.2.2.1
  have hfrW := hP.2.2.2.2.2
  have hst : ∀ a : UInt16, sidePcs' a = true → a ≠ stop := hstop
  refine Reach.trans (sideStart stop hstop sp ram prg h1code htcode hacode hbcode hgcode h3code h4code t4 buf hcf hpos
    u hP) ?_
  rintro ⟨⟨pc1, a1, x1, y1, s1, p1⟩, r1, prg1, cyc1, bad1⟩ ⟨⟨⟨hb, hpr, hs, hI1⟩, hk, h0fin, hfin⟩, hz, hnz⟩
  dsimp only at hb hpr hs hI1 hk h0fin hfin
  subst hb
  subst s1 prg1
  have hsz : sideHitProbe prg u.ram ≠ 0 := by
    intro h; rw [hz h] at hact; exact absurd hact (by simp)
  obtain ⟨hpc, ha, -, h2, h6, h7⟩ := hfin hsz
  obtain ⟨hsa, hcell⟩ := hnz hsz
  rw [hsa] at hact
  have hc : sideTile prg u.ram (sideHitProbe prg u.ram) = c := by injection hact with h; injection h
  subst hpc ha
  rw [hc]
  have hcoin : c = 0xC2 ∨ c = 0xC3 := by simpa [coinT] using hcn
  refine Reach.trans (fun m => csmCoin stop (fun a h => hst a (by revert h; unfold sidePcs' hcPcs gocPcs; bv_decide)) m
    _ x1 y1 sp p1 r1 prg cyc1 h1code h3code htcode hI1 hcoin) ?_
  rintro ⟨⟨pc2, a2, x2, y2, s2, p2⟩, ram2, prg2, cyc2, bad2⟩ ⟨hb, hpr, hs, hI2, hpc, hfr⟩
  dsimp only at hb hpr hs hI2 hpc hfr
  subst hb hpc
  subst prg2 s2
  have hk2 : ∀ i, sideScratch sp i = false → i ≠ 0xFE → ram2 i = u.ram i := fun i hi hfe => by
    rw [hfr i hfe (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)]
    exact hk i hi
  have herA : erAddr ram2 = sideCell t4 (bufMapOf buf) := by
    rw [← hcell]
    unfold erAddr bbAddr
    rw [hfr 2 (by decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide)
        (by simp [stackAt]; bv_decide),
      hfr 6 (by decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide)
        (by simp [stackAt]; bv_decide),
      hfr 7 (by decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide) (by simp [stackAt]; bv_decide)
        (by simp [stackAt]; bv_decide), h2, h6, h7]
    rfl
  have hin : inBuf (sideCell t4 (bufMapOf buf)) = true := by
    have h8 : ¬ (t4.s.y < 8) := by intro h; simp [sideAct, h] at hsa
    have hr : rowN t4.s.y 0x18 / 16 < 13 := by
      have := row_side _ (UInt8.not_lt.mp h8) hcf; simp only [rowN]; omega
    unfold sideCell
    split
    all_goals
      simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq]
      exact cellAddr_in _ _ hr
  have hv2 : ram2 0x300 ≤ 0xE0 := by
    rw [hk2 0x300 (by simp [sideScratch, stackAt]; bv_decide) (by decide)]; exact hv
  have hcp2 : ram2 0x753 = 0 := by
    rw [hk2 0x753 (by simp [sideScratch, stackAt]; bv_decide) (by decide), hfrW _ (by decide)]; exact hcp
  refine (handleCoin stop (fun a h => hst a (by revert h; unfold sidePcs'; intro h; simp [h])) sp ram2 prg hhcc her
    hrc hpb hgoc hout hpro hdig hera hsp hv2 hcp2 (by rw [herA]; exact hin) _ _ _ p2 _ hI2).imp ?_
  intro v hv'
  refine ⟨?_, ?_⟩
  · rintro rfl i hi
    rw [coin_caller_kept (by rw [herA]; exact hin) hv' i hi]
    exact hk2 i (caller_sideScratch i hi) (by simp only [callerByte] at hi; bv_decide)
  obtain ⟨hz', hT', hB⟩ := handleCoin_cells (by rw [herA]; exact hin) hv'
  obtain ⟨hf, hpc, -⟩ := hv'
  rw [herA] at hz' hB
  refine ⟨hf, hpc, ?_, hz', fun i h1 h2 hn => ?_⟩
  · rw [sides_small _ _ _ hcf, hact0, tR_congr hT']
    rcases hcoin with rfl | rfl
    all_goals
      simp only [sideHit_C2, sideHit_C3]
      rw [← hT]
      apply tR_congr; intro a ha
      exact hk2 a (tcells_side sp a ha) (by
        simp only [bonusTCells, List.mem_cons, List.not_mem_nil, or_false] at ha; revert ha; bv_decide)
  · rw [hB i (by simp only [inBuf, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩) hn,
      hk2 i (by simp only [sideScratch, stackAt]; revert h1 h2; bv_decide) (by revert h1; bv_decide)]
    exact hbuf i h1 h2

end

end Smb.Model.Game.BonusFoot
