import Smb.Model.Game.BonusSideCall
/- Adapted from old Routine/BonusL1Side.lean 245–329. Stack lemmas from BonusSideReturn. -/
namespace Smb.Model.Game.BonusFoot
open Smb Smb.Routine Smb.Symbolic Smb.Movement Smb.Model.Play
open Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin Smb.Routine.BonusCoinPath
open Smb.Routine.BonusSideBG
private theorem caller_sideScratch {engine : Bool} (i : UInt16) (hi : callerByte i engine = true) : sideScratch 0xF5 i = false := by
  simp only [callerByte, sideScratch, stackAt] at *
  bv_decide

private theorem caller_csm {engine : Bool} (c sp : UInt8) (r : UInt16 → UInt8) : CallerAt sp r (csmRam c sp r) engine := by
  rintro rfl i hi
  simp only [callerByte, csmRam, impedeRam, stackAt] at *
  bv_decide (config := {enums := false})

theorem pipeB {t : T} {c : UInt8} (h : ¬ pipeCond t c) :
    (t.s.st == 0 && t.s.face == 1 && (c == 0x6C || c == 0x1F)) = false := by
  unfold pipeCond at h
  by_cases a : t.s.st = 0 <;> by_cases b : t.s.face = 1 <;> by_cases e : c = 0x6C <;> by_cases f : c = 0x1F <;>
    simp_all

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
/-- **No coin and no side pipe at the acting tile**: the routine ends at `ExSCH` or `CheckSideMTiles`'s `rts` with `tR`
the model's `sides`. -/
theorem l1SidePlain_saved (h2code : CodeAt prg 0x5DFF stopPlayerMoveCode) (himcode : CodeAt prg 0x5F4B impedeCode)
    (h80 : t4.s.v ≠ 0x80)
    (hact : ∀ c d, sideAct t4 (tileAt (bufMapOf buf) t4 2 0x18) (tileAt (bufMapOf buf) t4 0x0D 0x18) = some (c, d) →
      coinT c = false ∧ ¬ pipeCond t4 c ∧ climbT c = false ∧ c ≠ 0x67 ∧ c ≠ 0x68 ∧ c ≠ 0xFF) (eng : Bool := false) :
    Reach stop ((6 + (8 + (100 + (100 + (8 + (100 + 100)))))) + 100) u (fun v => CallerAt sp u.ram v.ram eng ∧ Frame sp prg v ∧
      (v.regs.pc = 0xDD9B ∨ v.regs.pc = 0xDE02) ∧
      tR v.ram = sides t4 (tileAt (bufMapOf buf) t4 2 0x18) (tileAt (bufMapOf buf) t4 0x0D 0x18) ∧
      ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → v.ram i = buf i) := by
  have hT : tR u.ram = t4 := hP.2.2.1
  have hbuf := hP.2.2.2.2.1
  have hst : ∀ a : UInt16, sidePcs' a = true → a ≠ stop := hstop
  refine Reach.trans (sideStart stop hstop sp ram prg h1code htcode hacode hbcode hgcode h3code h4code t4 buf hcf hpos
    u hP) ?_
  rintro ⟨⟨pc1, a1, x1, y1, s1, p1⟩, r1, prg1, cyc1, bad1⟩ ⟨⟨⟨hb, hpr, hs, hI1⟩, hk, h0fin, hfin⟩, hz, hnz⟩
  dsimp only at hb hpr hs hI1 hk h0fin hfin
  subst hb
  subst s1 prg1
  have hT1 : tR r1 = t4 := by rw [← hT]; exact tR_congr (fun a ha => hk a (tcells_side sp a ha))
  have hbuf1 : ∀ i : UInt16, 0x500 ≤ i → i ≤ 0x69F → r1 i = buf i := fun i a b =>
    (hk i (by simp only [sideScratch, stackAt]; revert a b; bv_decide)).trans (hbuf i a b)
  have saved : CallerAt sp u.ram r1 eng := by
    rintro rfl i hi; exact hk i (caller_sideScratch i hi)
  rw [sides_small _ _ _ hcf]
  by_cases hsz : sideHitProbe prg u.ram = 0
  · have hpc := h0fin hsz
    subst hpc
    rw [hz hsz]
    exact reach_of' ⟨saved, ⟨rfl, rfl, rfl, hI1⟩, Or.inl rfl, hT1, hbuf1⟩
  · obtain ⟨hpc, ha, h0, -, -, -⟩ := hfin hsz
    obtain ⟨hsa, -⟩ := hnz hsz
    subst hpc ha
    rw [hsa]
    generalize sideTile prg u.ram (sideHitProbe prg u.ram) = c at *
    generalize sideOf prg u.ram = d at *
    obtain ⟨hcn, hpn, hcl, h67, h68, hFF⟩ := hact c d hsa
    have hcoin : (c == 0xC2 || c == 0xC3) = false := by simpa [coinT] using hcn
    have e1D : r1 0x1D = t4.s.st := by rw [← hT1]; rfl
    have e33 : r1 0x33 = t4.s.face := by rw [← hT1]; rfl
    have hpb := pipeB hpn
    have hpipe : (r1 0x1D == 0 && r1 0x33 == 1 && (c == 0x6C || c == 0x1F)) = false := by rw [e1D, e33]; exact hpb
    have hclb : climbable c = false := by rw [climbable_eq]; exact hcl
    intro m
    obtain ⟨j, p', a', x', y', c', e, hp'⟩ := csm_call stop (fun a h => hst a (by revert h; unfold sidePcs'; bv_decide))
      m c x1 y1 sp p1 r1 prg cyc1 false h1code h2code h3code h4code himcode htcode hI1 hcoin hpipe
    refine ⟨j, _, e, saved.trans (caller_csm c sp r1), ⟨rfl, rfl, rfl, hp'⟩, Or.inr ?_, ?_, fun i a b => ?_⟩
    · show (bif climbable c then (0xDE2E : UInt16) else 0xDE02) = 0xDE02
      rw [hclb]; rfl
    · show tR (csmRam c sp r1) = _
      rw [tR_csmRam]
      have hsb : springBusy c r1 = false := by simp [springBusy, h67, h68]
      by_cases hh : hiddenBlock c = true
      · simp only [hh, Bool.not_true, Bool.false_and, Bool.cond_false]
        rw [hT1]
        have : c = 0x5F ∨ c = 0x60 := by simpa [hiddenBlock] using hh
        rcases this with rfl | rfl <;> simp [sideHit]
      · simp only [Bool.not_eq_true] at hh
        simp only [hh, hclb, hsb, Bool.not_false, Bool.and_self, Bool.cond_true]
        rw [h0, tR_impedeRam _ _ (by rw [← hT1] at h80; exact h80), hT1]
        have hn5F : c ≠ 0x5F := by intro e; simp [hiddenBlock, e] at hh
        have hn60 : c ≠ 0x60 := by intro e; simp [hiddenBlock, e] at hh
        simp [sideHit, hFF, hn5F, hn60, hcl, hcn, hpb]
    · show csmRam c sp r1 i = buf i
      rw [← hbuf1 i a b]
      simp only [csmRam, impedeRam, stackAt]
      revert a b; bv_decide
end
#print axioms l1SidePlain_saved
end Smb.Model.Game.BonusFoot
