import Smb.Sim.SideClimbLower

/-! Compose the scan as in old Routine/BonusSideBG.sideScan. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG
set_option linter.unusedVariables false
/-- A lower probe selected after the upper probes pass over the shaft.
The left probe has priority, including over a pole to the right. -/
structure Branch (R prg : UInt16 → UInt8) (k : UInt8) : Prop where
  height : 0x20 ≤ R 0xCE ∧ R 0xCE < 0xCF
  first : upperHit (sideTile prg R 3) = false
  which : k = 4 ∨ (k = 6 ∧ sideTile prg R 4 = 0 ∧ upperHit (sideTile prg R 5) = false)
  pole : sideTile prg R k = 0x24 ∨ sideTile prg R k = 0x25

def Hit (sp : UInt8) (R prg : UInt16 → UInt8) (k : UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ SK sp R t ∧ t.regs.pc = 0xDD9C ∧
  (t.regs.a = 0x24 ∨ t.regs.a = 0x25) ∧ t.ram 4 = R 0x86 &&& 15 ∧
  t.ram 6 = bbLo prg R 0 (R 0xEB + k)

set_option maxHeartbeats 450000 in
theorem scan (sp : UInt8) (R prg : UInt16 → UInt8)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (heb : R 0xEB < 0x16) (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false)
    (k : UInt8) (b : Branch R prg k) :
    Reach 0xB15D (6 + (8 + (100 + (100 + (8 + (100 + 100)))))) ⟨⟨0xDD5E,a,x,y,sp,p⟩,R,prg,cyc,false⟩
      (Hit sp R prg k) := by
  have hst : ∀ a : UInt16, scanPcs a = true → a ≠ 0xB15D := by
    intro a h e; subst a; revert h; decide
  have e3 : R 0xEB + 2 + 1 = R 0xEB + 3 := by bv_decide
  have e4 : R 0xEB + 3 + 1 = R 0xEB + 4 := by bv_decide
  have e5 : R 0xEB + 4 + 1 = R 0xEB + 5 := by bv_decide
  have e6 : R 0xEB + 5 + 1 = R 0xEB + 6 := by bv_decide
  have y3 : R 0xEB + 3 < 0x1C := by revert heb; bv_decide
  have y4 : R 0xEB + 3 + 1 < 0x1C := by revert heb; bv_decide
  have y5 : R 0xEB + 5 < 0x1C := by revert heb; bv_decide
  have y6 : R 0xEB + 5 + 1 < 0x1C := by revert heb; bv_decide
  have c21 : (2 : UInt8) - 1 ≠ 0 := by decide
  have L := stepLoop 0xB15D sp R prg hst h1code
  have U := stepUpper 0xB15D hst sp R prg h1code htcode hbcode hgcode
  have D := stepNibble 0xB15D hst sp R prg h1code hbcode hgcode
  -- the prologue
  refine Reach.trans (P := Lp sp R prg (R 0xEB + 2) 2) (fun m => ?_) ?_
  · obtain ⟨j, u, e, hb, hpr, hs, hI', hpc, hy, h0, hfr⟩ := sidePro 0xB15D
      (fun a h => hst a (by revert h; unfold scanPcs; bv_decide)) m a x y sp p R prg cyc h1code hI
    exact ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, hy, h0, fun i hi => hfr i (by
      intro he; subst he; simp [sideScratch] at hi)⟩
  intro t hL
  have lo := b.height.1
  have hi := b.height.2
  have hD : ¬ (R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE) := by revert lo hi; bv_decide
  have hE : ¬ 0xE4 ≤ R 0xCE := by revert hi; bv_decide
  have h3 : upperHit (bbTile prg R 0 (R 0xEB + 3)) = false := b.first
  have pole := b.pole
  have doneHit (c : UInt8) (u : Plain) (hit : HitAt sp R prg (R 0xEB + k) c u)
      (nib : u.ram 4 = R 0x86 &&& 15) : Hit sp R prg k u := by
    obtain ⟨frame,sk,pc,acc,_,_,col,_⟩ := hit
    exact ⟨frame,sk,pc,by rw [acc]; exact pole,nib,col⟩
  have nz : sideTile prg R k ≠ 0 := by rcases pole with e|e <;> rw [e] <;> decide
  refine Reach.trans (L _ _ t hL) ?_
  rintro t (⟨_,_,_,he⟩ | ⟨_,hl⟩ | ⟨hU,_,_⟩)
  · exact absurd he hE
  · exact absurd hl (UInt8.not_lt.mpr lo)
  rw [e3] at hU
  refine Reach.trans (U _ _ y3 t hU) ?_
  rintro t (⟨_,hu⟩|⟨hB,_⟩)
  · exact Bool.false_ne_true (h3.symm.trans hu) |>.elim
  refine Reach.trans (D _ _ y4 t hB) ?_
  rintro t (⟨_,_,_,hc⟩|⟨hit,nib,_,_,ht⟩|⟨_,_,ht,hn,_⟩)
  · exact absurd hc hD
  · rw [e4] at hit ht
    rcases b.which with rfl|⟨_,z,_⟩
    · exact Reach.of (doneHit _ _ hit nib)
    · exact False.elim (ht z)
  · rw [e4] at ht hn
    rcases b.which with rfl|⟨rfl,_,h5⟩
    · exact False.elim (nz ht)
    change upperHit (bbTile prg R 0 (R 0xEB + 5)) = false at h5
    refine Reach.trans (L _ _ t (hn c21)) ?_
    rintro t (⟨_,_,_,he⟩ | ⟨_,hl⟩ | ⟨hU,_,_⟩)
    · exact absurd he hE
    · exact absurd hl (UInt8.not_lt.mpr lo)
    rw [e5] at hU
    refine Reach.trans (U _ _ y5 t hU) ?_
    rintro t (⟨_,hu⟩|⟨hB,_⟩)
    · exact Bool.false_ne_true (h5.symm.trans hu) |>.elim
    refine (D _ _ y6 t hB).imp ?_
    rintro t (⟨_,_,_,hc⟩|⟨hit,nib,_,_,_⟩|⟨_,_,ht,_,_⟩)
    · exact absurd hc hD
    · rw [e6] at hit; exact doneHit _ _ hit nib
    · rw [e6] at ht; exact False.elim (nz ht)

#print axioms scan
end Smb.Sim.SideClimb
