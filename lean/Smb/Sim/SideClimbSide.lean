import Smb.Sim.SideClimbModel

/-! Both pole checks after foot processing. The off-window arm does not
write player state. Routine 5 in the window repositions the player
without the fresh flagpole grab. Composition follows old BonusSideCompose. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def SidePost (sp : UInt8) (R P : Ram) (k : UInt8) (u : Plain) : Prop :=
  Frame sp P u ∧ (u.regs.pc = 0xDE38 ∨ u.regs.pc = 0xDEBC) ∧
  ∀ i, sideScratch sp i = false → u.ram i = sideApply P R k i

private theorem snap_frame {R r P : Ram} {k sp : UInt8}
    (hk : ∀ i, sideScratch sp i = false → r i = R i) (col : r 6 = column P R k)
    (i : UInt16) (hi : sideScratch sp i = false) :
    snap (r 6) r i = snap (column P R k) R i := by
  rw [col]
  simp only [snap,hk i hi,hk 0x86 (by simp only [sideScratch,stackAt]; bv_decide),
    hk 0x33 (by simp only [sideScratch,stackAt]; bv_decide),
    hk 0x71B (by simp only [sideScratch,stackAt]; bv_decide),
    hk 0x71C (by simp only [sideScratch,stackAt]; bv_decide)]

theorem side_run (sp : UInt8) (R P : Ram)
    (sc : CodeAt P 0x5D5E sideCheckCode) (tc : CodeAt P 0x5F8B tileClassCode)
    (bb : CodeAt P 0x63B0 blockBufferCode) (ga : CodeAt P 0x1BDD getBlockBufferAddrCode)
    (inv : CodeAt P 0x5EBD chkInvisibleCode) (js : CodeAt P 0x5EDD chkJumpspringCode)
    (cc : CodeAt P 0x5E29 climbCode) (vc : CodeAt P 0x5E88 putOnVineCode)
    (ac : CodeAt P 0x5E25 climbAdderData)
    (eb : R 0xEB < 0x16) (eng : R 14 = 5) (face : R 0x33 = 1 ∨ R 0x33 = 2)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false)
    (k : UInt8) (b : Branch R P k) :
    Reach 0xB15D (422 + (60 + (30 + 30))) ⟨⟨0xDD5E,a,x,y,sp,p⟩,R,P,cyc,false⟩
      (SidePost sp R P k) := by
  refine Reach.trans (scan sp R P sc tc bb ga eb a x y p cyc irq k b) ?_
  rintro ⟨⟨pc,a1,x1,y1,s1,p1⟩,r1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,hk,hpc,tile,nib,col⟩
  dsimp only at hb hpr hs hi hpc tile nib col
  subst hb hpc prg1 s1
  refine Reach.trans (P := GatePost sp r1 P) (K1 := 60) (K2 := 30 + 30)
    (fun m => toGate 0xB15D (fun a h e => by subst a; revert h; decide)
      m a1 x1 y1 sp p1 r1 P cyc1 sc inv js tc hi tile) ?_
  rintro ⟨⟨pc,a2,x2,y2,s2,p2⟩,r2,prg2,cyc2,bad2⟩ ⟨hb,hpr,hs,hi,hpc,tile2,fr⟩
  dsimp only at hb hpr hs hi hpc tile2 fr
  subst hb hpc prg2 s2
  have nk (i : UInt16) (h : i < 0x100 ∨ 0x1FF < i) : r2 i = r1 i :=
    fr i (by unfold stackAt; revert h; bv_decide) (by unfold stackAt; revert h; bv_decide)
      (by unfold stackAt; revert h; bv_decide) (by unfold stackAt; revert h; bv_decide)
  have same (i : UInt16) (h : sideScratch sp i = false) : r2 i = R i := by
    have w := hk i h
    simp only [sideScratch,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
    exact (fr i h.1.1.1.1.1.2 h.1.1.1.1.2 h.1.1.1.2 h.1.1.2).trans w
  have he : r2 14 = 5 := (same _ (by simp only [sideScratch,stackAt]; bv_decide)).trans eng
  have col2 : r2 6 = column P R k := (nk _ (by decide)).trans col
  have win : inWindow r2 = window R := by unfold inWindow window; rw [nk 4 (by decide),nib]
  refine Reach.trans (P := Gated sp r2 P) (K1 := 30) (K2 := 30)
    (fun m => gate 0xB15D (fun a h e => by subst a; revert h; decide)
      m a2 x2 y2 sp p2 r2 P cyc2 cc hi tile2 he) ?_
  rintro ⟨⟨pc,a3,x3,y3,s3,p3⟩,r3,prg3,cyc3,bad3⟩ ⟨⟨hb,hpr,hs,hi⟩,hr,hpc⟩
  dsimp only at hb hpr hs hi hr hpc
  subst hb r3 prg3 s3 pc
  rw [win]
  cases w : window R
  · exact Reach.of ⟨⟨rfl,rfl,rfl,hi⟩,.inl rfl,fun i h => by
      unfold sideApply; rw [w]; exact same i h⟩
  · have hf : r2 0x33 = 1 ∨ r2 0x33 = 2 := by
      rw [same _ (by simp only [sideScratch,stackAt]; bv_decide)]; exact face
    intro m
    obtain ⟨j,t,e,frame,pc,ram⟩ := putOnVine 0xB15D (fun a h e => by subst a; revert h; decide)
      m a3 x3 y3 sp p3 r2 P cyc3 vc ac hi hf
    refine ⟨j,t,e,frame,.inr pc,fun i h => ?_⟩
    unfold sideApply
    rw [w,ram]
    exact snap_frame same col2 i h

#print axioms side_run
end Smb.Sim.SideClimb
