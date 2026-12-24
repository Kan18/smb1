import Smb.Level.Room.WalkKeep

/-!
# The call of `PlayerBGCollision` in the room: the cells it keeps, through the side checks

A port of `RoomCoverageRest` and `RoomCoverageSide`; see `WalkKeep`.
-/
namespace Smb.Level.Room.Call
open Smb Smb.Plan Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Model.Game Smb.Movement
open Smb.Routine Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin
open Smb.Routine.BonusCoinPath
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Model.Game.BonusCoinLink (bufMapOf tR projections_agree)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

open BonusFoot Smb.Symbolic
open Smb.Model.Game.BonusCoinLink (bufMapOf_congr)

set_option maxHeartbeats 8000000 in
theorem chk_spring (a sp : UInt8) (ram prg : UInt16 → UInt8)
    (hs : (a != 0x67 && a != 0x68) = true)
    (he : ram 0x70E = 0) :
    chkFoot_ram a sp ram prg 0x70E = 0 := by
  simp only [bne] at hs
  simp only [chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6,
      chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15,
      chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23]
  sym_exec [climbable, climbExt, pipeDown, bne] at *
  all_goals
      fun_congr
      bv_decide (config := { enums := false })

def RestWithSpring (sp : UInt8) (ram prg : UInt16 → UInt8) (d : Bool) (t3 : T) (buf : UInt16 → UInt8) (v300 : UInt8)
    (u : Plain) : Prop :=
  Frame sp prg u ∧ (∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → u.ram i = buf i) ∧
  ((u.regs.pc = 0xDF8A ∧ feetV d t3 (tileAt (bufMapOf buf) t3 3 0x20) (tileAt (bufMapOf buf) t3 0x0C 0x20) = none ∧
      tR u.ram = impede t3 t3.s.move) ∨
   (u.regs.pc = 0xDD5E ∧
      feetV d t3 (tileAt (bufMapOf buf) t3 3 0x20) (tileAt (bufMapOf buf) t3 0x0C 0x20) = some (tR u.ram) ∧
      u.ram 0xEB = 0x0E ∧ u.ram 0x300 = v300 ∧ u.ram 0x70E = 0 ∧ (∀ i, W2 i = false → u.ram i = ram i)))

set_option maxHeartbeats 8000000 in
theorem foot_rest (stop : UInt16) (hstop : ∀ a : UInt16, footPcs' a = true → a ≠ stop) (sp : UInt8)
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
    Reach stop (100 + (100 + 80)) u (fun v => RestWithSpring sp ram prg d t3 buf (u.ram 0x300) v ∧ CallerAt sp u.ram v.ram eng) := by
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
  unfold RestWithSpring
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
    all_goals (revert hi; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]; bv_decide)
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
        rw [ite_eq_left (by rw [hfg] at *; simpa using hg.1)]
        rw [ite_eq_right]; rw [hr24] at hg; revert hg; bv_decide
      · (try dsimp only)
        rw [tR_congr (fun a ha => chkFoot_impede c sp r2 prg a ha hclimb hg),
          tR_impedeRam r2 _ (by rw [← hT2] at h80; exact h80), hT2,
          show r2 0x45 = t3.s.move by rw [← hT2]; rfl]
    · right
      simp only [Bool.not_eq_true] at hg
      rw [hg]; simp only [Bool.cond_false]
      refine ⟨by first | rfl | trivial, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
      · (try dsimp only)
        rw [tR_congr (fun a ha => chkFoot_land c sp r2 prg a ha hclimb (by simp [h67, h68])
          hg h70E2 (by rw [hpd]; simp)), tR_landRam, hT2]
        by_cases hgg : (footGround c r2 && r2 4 < 5) = true
        · rw [hgg]; simp only [Bool.cond_true]
          rw [hfg] at hgg; simp only [Bool.and_eq_true] at hgg
          rw [ite_eq_left (by simpa using hgg.1), ite_eq_left (by rw [hr24] at hgg; exact of_decide_eq_true hgg.2)]
          rw [← hT2]; rfl
        · simp only [Bool.not_eq_true] at hgg
          rw [hgg]; simp only [Bool.cond_false]
          by_cases hg1 : footGround c r2 = true
          · exfalso
            have h5 : 5 ≤ r2 4 := by simpa [hg1] using hgg
            simp [hg1, h5] at hg
          · rw [ite_eq_right (by rw [← hfg]; exact hg1)]
      · (try dsimp only); rw [chkFoot_keep c sp r2 prg _ (by decide), hfr12 _ (by decide) (by decide) (by decide)]; exact heb
      · (try dsimp only); rw [chkFoot_keep c sp r2 prg _ (by decide), hfr12 _ (by decide) (by decide) (by decide)]
      · exact chk_spring c sp r2 prg (by simp [h67, h68]) h70E2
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
    refine reach_of' ⟨⟨⟨rfl, rfl, rfl, hI2⟩, hbuf2, Or.inr ⟨rfl, ?_, ?_, ?_, ?_, fun i hi => ?_⟩⟩, saved1.trans saved2⟩
    · (try dsimp only); rw [hfeet, hT2]
      have h0' : (bif fL prg r == 0 then fR prg r else fL prg r) = 0 := by
        revert hz; by_cases h : fL prg r = 0 <;> simp [h]
      rw [h0']; simp
    · (try dsimp only); rw [hfr12 _ (by decide) (by decide) (by decide)]; exact heb
    · (try dsimp only); rw [hfr12 _ (by decide) (by decide) (by decide)]
    · (try dsimp only); rw [hfr12 _ (by decide) (by decide) (by decide)]; exact hr70E
    · (try dsimp only); rw [hrw2 i hi]; exact hfr i (by simp only [W2, Bool.or_eq_false_iff] at hi; exact hi.1)

theorem from_rest {r s : Ram} (spring : r 0x70E = 0) (kept : s 0x70E = 0)
    (copy : ∀ i, W2 i = false → s i = r i) : CallerCopy r s := by
  have ck : callerCells.all (fun i => i == 0x70E || !W2 i) = true := by native_decide
  intro i hi
  have h := List.all_eq_true.mp ck i hi
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  rcases h with rfl|ok
  · exact kept.trans spring.symm
  · exact copy _ ok


open BonusFoot Smb.Symbolic Smb.Routine.BonusSideBG
open Smb.Model.Game.BonusCoinLink (cellAddr_in rowN)

private theorem caller_sideScratch {engine : Bool} (i : UInt16) (hi : callerByte i engine = true) : sideScratch 0xF5 i = false := by
  simp only [callerByte, sideScratch, stackAt] at *
  bv_decide

section
variable (stop : UInt16) (hstop : ∀ a : UInt16, sidePcs' a = true → a ≠ stop)  (ram prg : UInt16 → UInt8)
  (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
  (hacode : CodeAt prg 0x63AD adderCode)
  (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
  (h3code : CodeAt prg 0x5EBD chkInvisibleCode) (h4code : CodeAt prg 0x5EDD chkJumpspringCode)
  (t4 : T) (buf : UInt16 → UInt8) (hcf : t4.s.y < 0xCF) (hpos : t4.pos >>> 16 = 0)
  (u : Plain) (hP : SidePre 0xF5 ram prg t4 buf u)
include hstop h1code htcode hacode hbcode hgcode h3code h4code hcf hpos hP

set_option maxHeartbeats 8000000 in
/-- **A side coin**: `HandleCoinMetatile` takes it; `tR` is `t4` (the model's `sides` at a coin) and the coin's cell 0. -/
theorem side_saved
    (hhcc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
    (hpb : CodeAt prg 0x0A97 pbCode)
    (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
    (hdig : CodeAt prg 0x0F68 FlagPost.digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : (0x44 : UInt8) ≤ 0xF5)
    (hv : u.ram 0x300 ≤ 0xE0) (hcp : ram 0x753 = 0)
    (c d : UInt8) (hact : sideAct t4 (tileAt (bufMapOf buf) t4 2 0x18) (tileAt (bufMapOf buf) t4 0x0D 0x18) = some (c, d))
    (hcn : coinT c = true) :
    Reach stop ((6 + (8 + (100 + (100 + (8 + (100 + 100)))))) + (40 + 568)) u (CallerPost prg u.ram) := by
  have hfrW := hP.2.2.2.2.2
  have hst : ∀ a : UInt16, sidePcs' a = true → a ≠ stop := hstop
  refine Reach.trans (sideStart stop hstop 0xF5 ram prg h1code htcode hacode hbcode hgcode h3code h4code t4 buf hcf hpos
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
    _ x1 y1 0xF5 p1 r1 prg cyc1 h1code h3code htcode hI1 hcoin) ?_
  rintro ⟨⟨pc2, a2, x2, y2, s2, p2⟩, ram2, prg2, cyc2, bad2⟩ ⟨hb, hpr, hs, hI2, hpc, hfr⟩
  dsimp only at hb hpr hs hI2 hpc hfr
  subst hb hpc
  subst prg2 s2
  have hk2 : ∀ i, sideScratch 0xF5 i = false → i ≠ 0xFE → ram2 i = u.ram i := fun i hi hfe => by
    rw [hfr i hfe (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)
      (by revert hi; simp only [sideScratch, stackAt]; bv_decide)]
    exact hk i hi
  have herA : erAddr ram2 = sideCell t4 (bufMapOf buf) := by
    rw [← hcell]
    unfold erAddr bbAddr
    rw [hfr 2 (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hfr 6 (by decide) (by decide) (by decide) (by decide)
        (by decide),
      hfr 7 (by decide) (by decide) (by decide) (by decide)
        (by decide), h2, h6, h7]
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
    rw [hk2 0x300 (by decide) (by decide)]; exact hv
  have hcp2 : ram2 0x753 = 0 := by
    rw [hk2 0x753 (by decide) (by decide), hfrW _ (by decide)]; exact hcp
  refine (handleCoin stop (fun a h => hst a (by revert h; unfold sidePcs'; intro h; simp [h])) 0xF5 ram2 prg hhcc her
    hrc hpb hgoc hout hpro hdig hera hsp hv2 hcp2 (by rw [herA]; exact hin) _ _ _ p2 _ hI2).imp ?_
  intro v post
  have addr : inBuf (erAddr ram2) = true := by rw [herA]; exact hin
  refine ⟨post.1,post.2.1,?_,?_⟩
  · intro i hi
    rw [coin_caller_kept addr post i hi]
    exact hk2 i (caller_sideScratch i hi) (by simp only [callerByte] at hi; bv_decide)
  · refine CallerCopy.trans (s := ram2) ?_ (caller_coin addr post)
    have ck : callerCells.all (fun i => !sideScratch 0xF5 i && i != 0xFE) = true := by native_decide
    intro i hi
    have k := List.all_eq_true.mp ck i hi
    simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at k
    exact hk2 i k.1 k.2

end

theorem side_caller {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r) {t u : T} (fs : NormalFeet (bufMapOf r) t)
    (spring : r 0x70E = 0) (speed : t.s.v ≠ 0x80) (high : t.s.y < 207)
    (reaches : feet (bufMapOf r) t = some u) (pg : u.pos >>> 16 = 0) (yh : u.s.y < 207)
    {c d : UInt8} (scan : side (bufMapOf r) u = some (c,d)) (coin : coinT c = true) :
    AfterHead P r t (280 + (6 + (8 + (100 + (100 + (8 + (100 + 100))))) + (40 + 568))) := by
  intro v hv h300 exactRam
  have saved := prefix_saved exactRam
  apply Reach.trans (foot_rest 0xB15D (fun a ha e => by subst a; revert ha; decide) 0xF5 r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (rom_byte image _ (by decide) (by native_decide)) (pickup_code image)
    h.page spring false t r high speed fs.miss fs.noAxe fs.noSpring1 fs.noSpring2 fs.noPipe v hv)
  rintro w ⟨⟨frame,blocks,(⟨_,stops,_⟩|⟨pc,someU,eb,vr,zero,keep⟩)⟩,kept⟩
  · change feet (bufMapOf r) t = none at stops
    rw [reaches] at stops; contradiction
  · change feet (bufMapOf r) t = some (tR w.ram) at someU
    have eq := Option.some.inj (someU.symm.trans reaches)
    have pre : SidePre 0xF5 r P u r w := ⟨frame,pc,eq,eb,blocks,keep⟩
    have bound : w.ram 0x300 ≤ 0xE0 := by rw [vr,h300]; exact h.vram
    apply (side_saved 0xB15D (fun a ha e => by subst a; revert ha; decide) r P
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) u r yh pg w pre
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (by decide) bound h.player c d scan coin).imp
    intro z post
    exact ⟨post.frame,post.pc,
      fun i hi => (post.saved i hi).trans ((kept rfl i hi).trans (saved i hi)),
      (from_rest spring zero keep).trans post.copy⟩


end Smb.Level.Room.Call
