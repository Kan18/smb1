import Smb.Sim.SideClimbSide
import Smb.Model.Game.BonusHeadRom

/-! Adapted from old Routine/BonusSideCompose.bgToScan. Use the current
PlayerBG prologue and foot summaries, and retain the post-foot state for
the independent pole continuation at either stack depth. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Abs Smb.Sim.Bgc
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusSideBG
open Smb.Model.Game.BonusHead.Rom (reach_of_call)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "pole_code" h:term:max : term =>
  `(codeAt_rom' $h (by native_decide) (by decide))

theorem body {s : Plain} (code : Code Slice.rom s) (ram : Ram) (sp k : UInt8) (g : Guard ram k)
    (same : AgM (sideInput ram) (bgFootRam sp s.prg ram))
    (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach 0xB15D (40 + (20 + (400 + 542))) ⟨⟨0xDC64,a,x,y,sp,p⟩,ram,s.prg,cyc,false⟩
      (SidePost sp (bgFootRam sp s.prg ram) s.prg k) := by
  let prg := s.prg
  have hP : PrgEq prg romB := prgEq_of_code code
  have hprecode : CodeAt prg 0x5C64 bgPreCode := pole_code code
  have hszcode : CodeAt prg 0x5C98 bgSizeCode := pole_code code
  have hgcode : CodeAt prg 0x5CAB gbbAdrCode := pole_code code
  have hhcode : CodeAt prg 0x5CBA headChkCode := pole_code code
  have hfcode : CodeAt prg 0x5CF6 doFootCheckCode := pole_code code
  have htcode : CodeAt prg 0x5F8B tileClassCode := pole_code code
  have hacode : CodeAt prg 0x63AD adderCode := pole_code code
  have hbcode : CodeAt prg 0x63B0 blockBufferCode := pole_code code
  have hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode := pole_code code
  have hcode : CodeAt prg 0x5D1D chkFootCode := pole_code code
  have hlcode : CodeAt prg 0x5D44 landPlyrCode := pole_code code
  have hccode : CodeAt prg 0x5F96 climbTilesCode := pole_code code
  have hicode : CodeAt prg 0x5EBD invisibleTilesCode := pole_code code
  have hjcode : CodeAt prg 0x5EC4 landCalleesCode := pole_code code
  have hpcode : CodeAt prg 0x5EEE pipeTestCode := pole_code code
  have himcode : CodeAt prg 0x5F4B impedeCode := pole_code code
  have h1code : CodeAt prg 0x5D5E sideCheckCode := pole_code code
  have h3code : CodeAt prg 0x5EBD chkInvisibleCode := pole_code code
  have h4code : CodeAt prg 0x5EDD chkJumpspringCode := pole_code code
  have hrts : prg 0x5F4A = 0x60 := (show CodeAt prg 0x5F4A [0x60] from pole_code code).1
  have hgo : bgPre_pc ram = 0xDC98 := by rw [bgPre_pc_eq,g.go]; rfl
  have hhc : headCoin prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,headCoin_prg hP,romB_cart]; exact g.hc
  have hhh : headHit prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,headHit_prg hP,romB_cart]; exact g.hh
  have hfc : footCoin prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,footCoin_prg hP,romB_cart]; exact g.fc
  have hfa : footAxeAt prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,footAxeAt_prg hP,romB_cart]; exact g.fa
  have hpe : pipeEntryAt prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,pipeEntryAt_prg hP,romB_cart]; exact g.pe
  have hsl : springLand prg (bgRam ram) (bgY ram) = false := by
    rw [bgRam_eq,bgY_eq,springLand_prg hP,romB_cart]; exact g.sl
  have hy := bgSize_y_lt (bgPre_ram ram)
  have htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    simp only [CodeAt, climbTilesCode, UInt16.reduceAdd] at hccode
    exact ⟨hccode.1, hccode.2.1, hccode.2.2.1, hccode.2.2.2.1⟩
  have htt : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4 := by
    have h := htcode
    simp only [CodeAt,tileClassCode,UInt16.reduceAdd] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hfoot : footCheck_pc (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = 0xDD5E := by
    rw [foot_pc _ _ _ _ htbl htt hhc hhh hfc hfa hpe hsl,footPc,impeded_prg hP,romB_cart,
      bgRam_eq,bgY_eq,g.imp]; rfl
  have eb : sideInput ram 0xEB = bgFootRam sp prg ram 0xEB := by
    unfold bgFootRam
    rw [foot_eb _ _ _ _ hfoot,bbOffset_prg hP,bgY_eq,sideEB]
  have heb : bgFootRam sp prg ram 0xEB < 0x16 := by rw [←eb,sideEB]; exact bbOff_lt (bgcY_lt _)
  have hs : footCheck_s (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = sp := by
    rw [footCheck_stack_normal _ _ _ _ htbl (Or.inl hfoot), bgSize_s_eq, bgPre_s_eq]
  refine Reach.trans (reach_of_call (fun m => bgPre_go_call 0xB15D
    (fun a h e => by subst a; revert h; decide) m a x y sp p ram prg cyc false hprecode
    hI hgo)) ?_
  rintro _ ⟨p1, rfl, hI1⟩
  refine Reach.trans (reach_of_call (fun m => bgSize_call 0xB15D
    (fun a h e => by subst a; revert h; decide) m _ _ _ _ p1 _ prg _ _ hszcode hI1)) ?_
  rintro _ ⟨p2, rfl, hI2⟩
  refine Reach.trans (reach_of_call (fun m => by
    have := footCheck_side_call 0xB15D (fun a h e => by subst a; revert h; decide) m
      (bgSize_a (bgPre_ram ram)) (bgSize_x (bgPre_x x)) (bgY ram) (bgSize_s (bgPre_s sp)) p2 (bgRam ram) prg
      (bgSize_cyc (bgPre_ram ram) (bgPre_cyc ram cyc)) (bgSize_bad (bgPre_bad false)) hgcode hhcode hfcode htcode
      hacode hbcode hbacode hcode hlcode hccode hicode hjcode hpcode hrts himcode hI2 hy hhc hhh hfc hfa hpe hfoot
    simp only [bgSize_pc] at this ⊢
    exact this)) ?_
  rintro _ ⟨p3, rfl, hI3⟩
  have hb3 : footCheck_bad (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg (bgSize_bad (bgPre_bad false)) = false := by
    rw [footCheck_bad_eq]; delta bgSize_bad bgPre_bad; rfl
  have hR : footCheck_ram (bgY ram) (bgSize_s (bgPre_s sp)) (bgRam ram) prg = bgFootRam sp prg ram := rfl
  rw [hs, hb3, hR]
  exact side_run sp _ prg h1code htcode hbcode hbacode h3code h4code
    (pole_code code) (pole_code code) (pole_code code) heb
    ((same _ (by decide)).symm.trans g.engine) (by rw [←same _ m33]; exact g.face)
    _ _ _ p3 _ hI3 k (branch_agree g.branch same eb (bgcY_lt _) (sideEB ram) hP)

#print axioms body
end Smb.Sim.SideClimb
