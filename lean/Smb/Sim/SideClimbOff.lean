import Smb.Sim.SideClimbBody
import Smb.Sim.Bgc.Plain

/-!
# The side check at the pole off the middle of its column, for any routine of the player

`HandleClimbing` (`$DE2E`) reads `$04` = `$86 & 15` first and returns at `$DE38` when it is not 6 to 9; only then does it read `$0E`. So off these 4 pixels
(`window` false) the run of `SideClimb.body` needs no hypothesis on `$0E` nor on `$33`. `GuardOff` is `Guard` without them.
`plain_off`: `jsr PlayerBGCollision` from `$B15A` with `S = $F7` (the depth of routine 8, as `Bgc.bgc_plain`) ends at `$B15D` with the state behind the feet, `sideInput r`,
outside `bgcOut`. `Branch8`, `scan8` are `Branch`, `scan` from height 8 on instead of `$20`.
-/
namespace Smb.Sim.SideClimb
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Abs Smb.Sim.Bgc
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusSideBG
open Smb.Model.Game.BonusHead.Rom (reach_of_call)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- `HandleClimbing` off the window: `$0E` is not read. -/
theorem gate_off (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDE2E ≤ a && a ≤ 0xDE7A || a == 0xDE88) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5E29 climbCode) (hI : (p &&& 4 == 0) = false) (off : inWindow ram = false) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE2E,a,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 =
      ((CPU.runTo stop (j+m)).run t).2 ∧ Frame sp prg t ∧ t.ram = ram ∧ t.regs.pc = 0xDE38 := by
  simp only [CodeAt, climbCode, UInt16.reduceAdd] at hcode
  have w : ram 4 < 6 ∨ (¬ ram 4 < 6 ∧ ¬ ram 4 < 10) := by
    revert off; unfold inWindow; generalize ram 4 = z; bv_decide
  rcases w with w | ⟨w, v⟩
  · generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE2E,_,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = f
    sym_run hrun [hcode,hI,w] until 56888
    all_goals
      intros
      clear hcode
      subst hrun
      reach_finish [Frame]
  · generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE2E,_,x,y,sp,p⟩,ram,prg,cyc,false⟩).2 = f
    sym_run hrun [hcode,hI,w,v] until 56888
    all_goals
      intros
      clear hcode
      subst hrun
      reach_finish [Frame]

/-- `Branch` at any height the lower probes look at: above `$20` the upper probes are not run (`$DD62`). -/
structure Branch8 (R prg : UInt16 → UInt8) (k : UInt8) : Prop where
  height : 8 ≤ R 0xCE ∧ R 0xCE < 0xCF
  first : 0x20 ≤ R 0xCE → upperHit (sideTile prg R 3) = false
  which : k = 4 ∨ (k = 6 ∧ sideTile prg R 4 = 0 ∧ (0x20 ≤ R 0xCE → upperHit (sideTile prg R 5) = false))
  pole : sideTile prg R k = 0x24 ∨ sideTile prg R k = 0x25

theorem to_lower (sp : UInt8) (R prg : UInt16 → UInt8)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (y c : UInt8) (hy : y + 1 < 0x1C) (hi : R 0xCE < 0xCF) (up : 0x20 ≤ R 0xCE → upperHit (bbTile prg R 0 (y + 1)) = false)
    (t : Plain) (h : Lp sp R prg y c t) : Reach 0xB15D (8 + 100) t (BHp sp R prg (y + 1) c) := by
  have hst : ∀ a : UInt16, scanPcs a = true → a ≠ 0xB15D := by
    intro a h e; subst a; revert h; decide
  have hE : ¬ 0xE4 ≤ R 0xCE := by revert hi; bv_decide
  refine Reach.trans (stepLoop 0xB15D sp R prg hst h1code y c t h) ?_
  rintro t (⟨_,_,_,he⟩ | ⟨hB,_⟩ | ⟨hU,lo,_⟩)
  · exact absurd he hE
  · exact Reach.of hB
  · refine Reach.imp (stepUpper 0xB15D hst sp R prg h1code htcode hbcode hgcode _ _ hy t hU) ?_
    rintro t (⟨_,hu⟩|⟨hB,_⟩)
    · exact Bool.false_ne_true ((up lo).symm.trans hu) |>.elim
    · exact hB

theorem pro_pcs (a : UInt16) (h : (0xDD5E ≤ a && a ≤ 0xDD66) = true) : scanPcs a = true := by
  revert h; unfold scanPcs; bv_decide
theorem mid_height {v : UInt8} (lo : 8 ≤ v) (hi : v < 0xCF) : ¬ (v < 8 ∨ 0xD0 ≤ v) := by bv_decide

theorem scan8 (sp : UInt8) (R prg : UInt16 → UInt8)
    (h1code : CodeAt prg 0x5D5E sideCheckCode) (htcode : CodeAt prg 0x5F8B tileClassCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hgcode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (heb : R 0xEB < 0x16) (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false)
    (k : UInt8) (b : Branch8 R prg k) :
    Reach 0xB15D (6 + ((8 + 100) + (100 + ((8 + 100) + 100)))) ⟨⟨0xDD5E,a,x,y,sp,p⟩,R,prg,cyc,false⟩
      (Hit sp R prg k) := by
  have hst : ∀ a : UInt16, scanPcs a = true → a ≠ 0xB15D := by
    intro a h e; subst a; revert h; decide
  have e3 : R 0xEB + 2 + 1 = R 0xEB + 3 := by bv_decide
  have e4 : R 0xEB + 3 + 1 = R 0xEB + 4 := by bv_decide
  have e5 : R 0xEB + 4 + 1 = R 0xEB + 5 := by bv_decide
  have e6 : R 0xEB + 5 + 1 = R 0xEB + 6 := by bv_decide
  have y3 : R 0xEB + 2 + 1 < 0x1C := by revert heb; bv_decide
  have y4 : R 0xEB + 3 + 1 < 0x1C := by revert heb; bv_decide
  have y5 : R 0xEB + 4 + 1 < 0x1C := by revert heb; bv_decide
  have y6 : R 0xEB + 5 + 1 < 0x1C := by revert heb; bv_decide
  have c21 : (2 : UInt8) - 1 ≠ 0 := by decide
  have L := to_lower sp R prg h1code htcode hbcode hgcode
  have D := stepNibble 0xB15D hst sp R prg h1code hbcode hgcode
  refine Reach.trans (P := Lp sp R prg (R 0xEB + 2) 2) (fun m => ?_) ?_
  · obtain ⟨j, u, e, hb, hpr, hs, hI', hpc, hy, h0, hfr⟩ := sidePro 0xB15D
      (fun a h => hst a (pro_pcs a h)) m a x y sp p R prg cyc h1code hI
    exact ⟨j, u, e, ⟨hb, hpr, hs, hI'⟩, hpc, hy, h0, fun i hi => hfr i (by
      intro he; subst he; simp [sideScratch] at hi)⟩
  intro t hL
  have lo := b.height.1
  have hi := b.height.2
  have hD : ¬ (R 0xCE < 8 ∨ 0xD0 ≤ R 0xCE) := mid_height lo hi
  have h3 : 0x20 ≤ R 0xCE → upperHit (bbTile prg R 0 (R 0xEB + 3)) = false := b.first
  have pole := b.pole
  have doneHit (c : UInt8) (u : Plain) (hit : HitAt sp R prg (R 0xEB + k) c u)
      (nib : u.ram 4 = R 0x86 &&& 15) : Hit sp R prg k u := by
    obtain ⟨frame,sk,pc,acc,_,_,col,_⟩ := hit
    exact ⟨frame,sk,pc,by rw [acc]; exact pole,nib,col⟩
  have nz : sideTile prg R k ≠ 0 := by rcases pole with e|e <;> rw [e] <;> decide
  refine Reach.trans (L _ _ y3 hi (by rw [e3]; exact h3) t hL) ?_
  intro t hB
  rw [e3] at hB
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
    change 0x20 ≤ R 0xCE → upperHit (bbTile prg R 0 (R 0xEB + 5)) = false at h5
    refine Reach.trans (L _ _ y5 hi (by rw [e5]; exact h5) t (hn c21)) ?_
    intro t hB
    rw [e5] at hB
    refine (D _ _ y6 t hB).imp ?_
    rintro t (⟨_,_,_,hc⟩|⟨hit,nib,_,_,_⟩|⟨_,_,ht,_,_⟩)
    · exact absurd hc hD
    · rw [e6] at hit; exact doneHit _ _ hit nib
    · rw [e6] at ht; exact False.elim (nz ht)

theorem branch8_agree {s f prg : Ram} {k y : UInt8} (b : Branch8 s cart k)
    (ha : AgM s f) (he : s 0xEB = f 0xEB) (hy : y < 3) (hoff : s 0xEB = bbOffset romB y)
    (hp : PrgEq prg romB) : Branch8 f prg k := by
  have ce : f 0xCE = s 0xCE := (ha _ mCE).symm
  have tile (i : UInt8) (c : ((i = 3 ∨ i = 5) ∧ 0x20 ≤ s 0xCE) ∨ ((i = 4 ∨ i = 6) ∧ 8 ≤ s 0xCE)) :
      sideTile prg f i = sideTile cart s i := by
    rw [show sideTile prg f i = sideTile cart f i by
      unfold sideTile; rw [bbTile_prg hp,romB_cart]]
    exact (sideTile_agree ha he hy hoff b.height.2 i c).symm
  have t4 := tile 4 (.inr ⟨.inl rfl,b.height.1⟩)
  have t6 := tile 6 (.inr ⟨.inr rfl,b.height.1⟩)
  refine ⟨by rw [ce]; exact b.height,fun h => ?_,?_,?_⟩
  · rw [ce] at h; rw [tile 3 (.inl ⟨.inl rfl,h⟩)]; exact b.first h
  · rcases b.which with e|⟨e,z,u⟩
    · exact .inl e
    · refine .inr ⟨e,by rw [t4]; exact z,fun h => ?_⟩
      rw [ce] at h; rw [tile 5 (.inl ⟨.inr rfl,h⟩)]; exact u h
  · rcases b.which with rfl|⟨rfl,_⟩
    · rw [t4]; exact b.pole
    · rw [t6]; exact b.pole

theorem side_run_off (sp : UInt8) (R P : Ram)
    (sc : CodeAt P 0x5D5E sideCheckCode) (tc : CodeAt P 0x5F8B tileClassCode)
    (bb : CodeAt P 0x63B0 blockBufferCode) (ga : CodeAt P 0x1BDD getBlockBufferAddrCode)
    (inv : CodeAt P 0x5EBD chkInvisibleCode) (js : CodeAt P 0x5EDD chkJumpspringCode)
    (cc : CodeAt P 0x5E29 climbCode)
    (eb : R 0xEB < 0x16) (off : window R = false)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false)
    (k : UInt8) (b : Branch8 R P k) :
    Reach 0xB15D (422 + (60 + 30)) ⟨⟨0xDD5E,a,x,y,sp,p⟩,R,P,cyc,false⟩
      (fun u => Frame sp P u ∧ u.regs.pc = 0xDE38 ∧ ∀ i, sideScratch sp i = false → u.ram i = R i) := by
  refine Reach.trans (scan8 sp R P sc tc bb ga eb a x y p cyc irq k b) ?_
  rintro ⟨⟨pc,a1,x1,y1,s1,p1⟩,r1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,hk,hpc,tile,nib,col⟩
  dsimp only at hb hpr hs hi hpc tile nib col
  subst hb hpc prg1 s1
  refine Reach.trans (P := GatePost sp r1 P) (K1 := 60) (K2 := 30)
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
  have win : inWindow r2 = false := by rw [← off]; unfold inWindow window; rw [nk 4 (by decide),nib]
  refine Reach.imp (P := fun u => Frame sp P u ∧ u.ram = r2 ∧ u.regs.pc = 0xDE38)
    (fun m => gate_off 0xB15D (fun a h e => by subst a; revert h; decide)
      m a2 x2 y2 sp p2 r2 P cyc2 cc hi win) ?_
  rintro u ⟨f, e, q⟩
  exact ⟨f, q, fun i h => by rw [e]; exact same i h⟩

/-- `Guard` off the middle 4 pixels of the column, with nothing about `$0E` or `$33`. -/
structure GuardOff (r : Ram) (k : UInt8) : Prop where
  go : bgcGo r = true
  hc : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  hh : headHit cart (bgcPre r) (bgcY (bgcPre r)) = false
  fc : footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  fa : footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  pe : pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  sl : springLand cart (bgcPre r) (bgcY (bgcPre r)) = false
  imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false
  off : window (sideInput r) = false
  branch : Branch8 (sideInput r) cart k

theorem GuardOff.agree {r u : Ram} {k : UInt8} (h : GuardOff r k) (ha : AgM r u) (sz : r 0x754 ≤ 1) :
    GuardOff u k := by
  have a := bgcPre_agree ha
  have c := preCE ha sz h.go
  have s := pre754 ha sz
  have m : AgM (sideInput r) (sideInput u) := sideRam_agree a c s
  have e : sideInput r 0xEB = sideInput u 0xEB := by rw [sideEB,sideEB,bgcY_agree a]
  have w : window (sideInput r) = window (sideInput u) := by unfold window; rw [m _ m86]
  refine ⟨(bgcGo_agree ha).symm.trans h.go,(headCoin_agree a c s).symm.trans h.hc,
    (headHit_agree a c s).symm.trans h.hh,(footCoin_agree a c s).symm.trans h.fc,
    (footAxeAt_agree a c s).symm.trans h.fa,(pipeEntryAt_agree a c s).symm.trans h.pe,
    (springLand_agree a c s).symm.trans h.sl,(impeded_agree a c s).symm.trans h.imp,
    w.symm.trans h.off,branch8_agree h.branch m e (bgcY_lt _) (sideEB r) ?_⟩
  rw [romB_cart]; exact fun _ => rfl

theorem body_off {s : Plain} (code : Code Slice.rom s) (ram : Ram) (sp k : UInt8) (g : GuardOff ram k)
    (same : AgM (sideInput ram) (bgFootRam sp s.prg ram))
    (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach 0xB15D (40 + (20 + (400 + 512))) ⟨⟨0xDC64,a,x,y,sp,p⟩,ram,s.prg,cyc,false⟩
      (fun u => Frame sp s.prg u ∧ u.regs.pc = 0xDE38 ∧ ∀ i, sideScratch sp i = false → u.ram i = bgFootRam sp s.prg ram i) := by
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
  exact side_run_off sp _ prg h1code htcode hbcode hbacode h3code h4code
    (pole_code code) heb (by rw [← g.off]; unfold window; rw [same _ m86])
    _ _ _ p3 _ hI3 k (branch8_agree g.branch same eb (bgcY_lt _) (sideEB ram) hP)

set_option linter.unusedVariables false in
theorem rts_38_F7 (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDE38) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5E38 = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDE38, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDE38, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

theorem off_input_push {r : Ram} {k : UInt8} (g : GuardOff r k) (sz : r 0x754 ≤ 1)
    {i : UInt16} (hi : bgcOut i = false) : sideInput r i = sideInput (pushB r) i := by
  have ha : AgM r (pushB r) := fun _ m => (pushB_agree r _ m).symm
  have a := bgcPre_agree ha
  have c := preCE ha sz g.go
  have s := pre754 ha sz
  cases hm : Mcell i
  · have ne : (i == 0xEB) = false ∧ i ≠ 0x1D ∧ i ≠ 0x490 := by
      revert hm hi; simp only [Mcell,bgcOut]; bv_decide
    simp only [sideInput,bgcSideRam,ne.1,Bool.cond_false]
    cases hw : bgcW.contains i
    · rw [footApply_other _ _ hw,footApply_other _ _ hw,bgcPre_other _ ne.2.1 ne.2.2,
        bgcPre_other _ ne.2.1 ne.2.2,pushB_other _ hi]
    · have eq := w_484 hw hm
      subst i
      rw [footApply_484,footApply_484,lands_agree a c s,bgcPre_other _ (by decide) (by decide),
        bgcPre_other _ (by decide) (by decide),pushB_other _ hi]
  · exact sideRam_agree a c s i hm

theorem off_foot {s : Plain} (code : Code Slice.rom s) {r : Ram} {k : UInt8} (g : GuardOff r k) {i : UInt16} (hi : bgcOut i = false) :
    sideInput r i = bgFootRam 0xF5 s.prg r i := by
  have hP := prgEq_of_code code
  have htbl : s.prg 0x5F96 = 0x24 ∧ s.prg 0x5F97 = 0x6D ∧ s.prg 0x5F98 = 0x8A ∧ s.prg 0x5F99 = 0xC6 := by
    have h : CodeAt s.prg 0x5F96 climbTilesCode := pole_code code
    simp only [CodeAt,climbTilesCode,UInt16.reduceAdd] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have htt : s.prg 0x5F8B = 0x10 ∧ s.prg 0x5F8C = 0x61 ∧ s.prg 0x5F8D = 0x88 ∧ s.prg 0x5F8E = 0xC4 := by
    have h : CodeAt s.prg 0x5F8B tileClassCode := pole_code code
    simp only [CodeAt,tileClassCode,UInt16.reduceAdd] at h
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  rw [bgFootRam_eq]
  have ne : (i == 0xEB) = false := by revert hi; simp only [bgcOut]; bv_decide
  simp only [sideInput,bgcSideRam,ne,Bool.cond_false]
  exact (foot_eq hP htbl htt g.hc g.hh g.fc g.fa g.pe g.sl hi).symm

theorem off_outside (i : UInt16) (hi : bgcOut i = false) : sideScratch 0xF5 i = false ∧ (i == 0xEB) = false := by
  revert hi; simp only [sideScratch,stackAt,bgcOut]; bv_decide

def PostF7 (r prg : Ram) (v : Plain) : Prop :=
  Frame 0xF7 prg v ∧ v.regs.pc = 0xB15D ∧ ∀ i, bgcOut i = false → v.ram i = sideInput r i

/-- **`PlayerBGCollision` where a side finds the pole off the middle of its column**, for any `$0E` for which the prologue goes on. -/
theorem plain_off (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A)
    (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false)
    {k : UInt8} (g : GuardOff s.ram k) (sz : s.ram 0x754 ≤ 1) :
    PostF7 s.ram s.prg ((CPU.runTo 0xB15D 1210).run s).2 := by
  have path : Reach 0xB15D (5 + (972 + 5)) s (PostF7 s.ram s.prg) := by
    have ha : AgM s.ram (pushB s.ram) := fun _ m => (pushB_agree s.ram _ m).symm
    have pushed := g.agree ha sz
    have ag : AgM (sideInput (pushB s.ram)) (bgFootRam 0xF5 s.prg (pushB s.ram)) :=
      fun i m => off_foot code pushed (mcell_out m)
    have jsr : Reach 0xB15D 5 s (fun u => ∃ a x y p c, u =
        ⟨⟨0xDC64,a,x,y,0xF5,p⟩,pushB s.ram,s.prg,c,false⟩ ∧ (p &&& 4 == 0) = false) := by
      intro m
      obtain ⟨j,a,x,y,p,c,e,i⟩ := jsr_call 0xB15D (fun a h e => by subst a; revert h; decide)
        m s.regs.a s.regs.x s.regs.y s.regs.p s.ram s.prg s.cyc false (pole_code code) irq
      rw [←pc,←sp,←ok] at e
      exact ⟨j,_,e,a,x,y,p,c,by rw [ok],i⟩
    refine Reach.trans jsr ?_
    rintro _ ⟨a,x,y,p,c,rfl,i⟩
    refine Reach.trans (body_off code _ _ _ pushed ag a x y p c i) ?_
    rintro ⟨⟨pc1,a1,x1,y1,s1,p1⟩,ram1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,site,keep⟩
    dsimp only at hb hpr hs hi site keep
    subst bad1 prg1 s1 pc1
    have stk (j : UInt16) (hj : j = 0x1F6 ∨ j = 0x1F7) : ram1 j = pushB s.ram j := by
      rw [keep j (by rcases hj with rfl|rfl <;> decide),bgFootRam_eq,footStack _ _ _ hj,
        bgcPre_other _ (by rcases hj with rfl|rfl <;> decide) (by rcases hj with rfl|rfl <;> decide)]
    have byte : CodeAt s.prg 0x5E38 [0x60] := pole_code code
    intro m
    obtain ⟨j,aa,xx,yy,pp,cc,e,irq⟩ := rts_38_F7 0xB15D (fun a h e => by subst a; revert h; decide)
      m a1 x1 y1 p1 ram1 s.prg cyc1 false byte.1 (stk _ (.inl rfl)) (stk _ (.inr rfl)) hi
    refine ⟨j,_,e,⟨rfl,rfl,rfl,irq⟩,rfl,fun i hi => ?_⟩
    have sk := (off_outside i hi).1
    show ram1 i = _
    rw [keep i sk,← off_foot code pushed hi,← off_input_push g sz hi]
  rw [show 1210 = 228 + (5 + (972 + 5)) from rfl]
  obtain ⟨j,v,eq,post⟩ := path 228
  rw [Slice.runTo_at 0xB15D _ v post.2.1] at eq
  rw [eq]; exact post

#print axioms plain_off
end Smb.Sim.SideClimb
