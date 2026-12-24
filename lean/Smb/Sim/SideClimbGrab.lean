import Smb.Sim.SideClimbGrabRun

/-!
# The fresh grab of the pole, as a closed form

`plain_grab`: `jsr PlayerBGCollision` from `$B15A` with `S = $F7`, `$0E` = 8 and a side probe on the pole at the middle 4 pixels of its column (`GuardOn`) ends at
`$B15D` with `grabbed r k` in every cell outside `bgcOut`.
-/
namespace Smb.Sim.SideClimb.Grab
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Abs Smb.Sim.Bgc Smb.Sim.SideClimb
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusSideBG
open Smb.Model.Game.BonusHead.Rom (reach_of_call)
set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

/-- The slots of bullets (`$33`) are emptied. -/
def swept (r : Ram) : Ram := fun i => bif cleared r i then 0 else r i

/-- **The state behind the grab**, from the state `q` his sides are checked in and the column of the pole. -/
def grabbedOf (col : UInt8) (q : Ram) : Ram := snap col (award (swept (arm q)))
def grabbed (r : Ram) (k : UInt8) : Ram := grabbedOf (column cart (sideInput r) k) (sideInput r)

theorem result_eq {q u : Ram} (h : ∀ i, bgcOut i = false → u i = q i) {i : UInt16} (hi : bgcOut i = false) :
    result 0xF5 (arm u) i = grabbedOf (u 6) q i := by
  have n : (i == 0) = false ∧ (i == stackAt 0xF5 0xFF) = false ∧ (i == stackAt 0xF5 0) = false := by
    revert hi; simp only [bgcOut, stackAt]; bv_decide
  have six : award (kill 0xF5 (arm u)) 6 = u 6 := rfl
  have c (j : UInt16) (hj : bgcOut j = false) : award (kill 0xF5 (arm u)) j = award (swept (arm q)) j := by
    have n : (j == 0) = false ∧ (j == stackAt 0xF5 0xFF) = false ∧ (j == stackAt 0xF5 0) = false := by
      revert hj; simp only [bgcOut, stackAt]; bv_decide
    have a (j : UInt16) (hj : bgcOut j = false) : arm u j = arm q j := by
      unfold arm; rw [h j hj, h 0x723 (by decide)]
    have k (j : UInt16) (hj : bgcOut j = false) (n : (j == 0) = false ∧ (j == stackAt 0xF5 0xFF) = false ∧ (j == stackAt 0xF5 0) = false) :
        kill 0xF5 (arm u) j = swept (arm q) j := by
      unfold kill swept cleared
      rw [n.1, n.2.1, n.2.2, a j hj, a 22 (by decide), a 23 (by decide), a 24 (by decide), a 25 (by decide), a 26 (by decide)]
      rfl
    unfold award
    rw [k j hj n, k 0xCE (by decide) (by decide)]
  unfold result grabbedOf
  rw [six]
  unfold snap
  rw [c i hi, c 0x86 (by decide), c 0x71C (by decide), c 0x33 (by decide), c 0x71B (by decide)]

theorem side_run_grab (sp : UInt8) (R P : Ram)
    (sc : CodeAt P 0x5D5E sideCheckCode) (tc : CodeAt P 0x5F8B tileClassCode)
    (bb : CodeAt P 0x63B0 blockBufferCode) (ga : CodeAt P 0x1BDD getBlockBufferAddrCode)
    (inv : CodeAt P 0x5EBD chkInvisibleCode) (js : CodeAt P 0x5EDD chkJumpspringCode)
    (cc : CodeAt P 0x5E29 climbCode)
    (vc : CodeAt P 0x5E88 putOnVineCode) (ac : CodeAt P 0x5E25 climbAdderData)
    (k0 : CodeAt P 0x1716 kill0Code) (k1 : CodeAt P 0x5E56 kill1Code)
    (eb : R 0xEB < 0x16) (eng : R 14 = 8) (near : window R = true)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false)
    (k : UInt8) (b : Branch8 R P k) :
    Reach 0xB15D (422 + (60 + (30 + (50 + (30 + 30))))) ⟨⟨0xDD5E,a,x,y,sp,p⟩,R,P,cyc,false⟩
      (fun u => Frame sp P u ∧ u.regs.pc = 0xDEBC ∧ ∃ q, (∀ i, sideScratch sp i = false → q i = R i) ∧ q 6 = column P R k ∧
        u.ram = result sp (arm q)) := by
  refine Reach.trans (scan8 sp R P sc tc bb ga eb a x y p cyc irq k b) ?_
  rintro ⟨⟨pc,a1,x1,y1,s1,p1⟩,r1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,hk,hpc,tile,nib,col⟩
  dsimp only at hb hpr hs hi hpc tile nib col
  subst hb hpc prg1 s1
  refine Reach.trans (P := GatePost sp r1 P) (K1 := 60) (K2 := 30 + (50 + (30 + 30)))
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
  have he : r2 14 = 8 := (same _ (by simp only [sideScratch,stackAt]; bv_decide)).trans eng
  have col2 : r2 6 = column P R k := (nk _ (by decide)).trans col
  have win : 6 ≤ r2 4 ∧ r2 4 ≤ 9 := by
    rw [nk 4 (by decide),nib]; revert near; unfold window; generalize R 0x86 = z; bv_decide
  refine Reach.trans (arm_run a2 x2 y2 sp p2 r2 P cyc2 cc hi he tile2 win) ?_
  rintro ⟨⟨pc,a,b,c,d,f⟩,r,q,k,w⟩ ⟨⟨⟨ok,pr,st,i⟩,site,mem⟩,acc⟩
  dsimp only at ok pr st i site mem acc
  subst w q d pc r a
  refine Reach.trans (kill_run b c sp f _ P k k0 k1 i) ?_
  rintro ⟨⟨pc,a,b,c,d,f⟩,r,q,k,w⟩ ⟨⟨ok,pr,st,i⟩,site,mem⟩
  dsimp only at ok pr st i site mem
  subst w q d pc r
  refine Reach.trans (award_run a b c sp f _ P k cc i) ?_
  rintro ⟨⟨pc,a,b,c,d,f⟩,r,q,k,w⟩ ⟨⟨ok,pr,st,i⟩,site,mem⟩
  dsimp only at ok pr st i site mem
  subst w q d pc r
  have face : award (kill sp (arm r2)) 0x33 = 1 := by
    have n : ((0x33 : UInt16) == stackAt sp 0xFF) = false ∧ ((0x33 : UInt16) == stackAt sp 0) = false := by unfold stackAt; bv_decide
    simp [award,kill,cleared,arm,n.1,n.2]
  refine Reach.imp (P := Snapped sp (award (kill sp (arm r2))) P)
    (fun m => putOnVine 0xB15D (fun a h e => by subst a; revert h; decide)
      m a b c sp f _ P k vc ac i (.inl face)) ?_
  rintro u ⟨fr,site,mem⟩
  exact ⟨fr,site,r2,same,col2,funext mem⟩

/-- `GuardOff` in the middle pixels, for a fresh grab. -/
structure GuardOn (r : Ram) (k : UInt8) : Prop where
  go : bgcGo r = true
  hc : headCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  hh : headHit cart (bgcPre r) (bgcY (bgcPre r)) = false
  fc : footCoin cart (bgcPre r) (bgcY (bgcPre r)) = false
  fa : footAxeAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  pe : pipeEntryAt cart (bgcPre r) (bgcY (bgcPre r)) = false
  sl : springLand cart (bgcPre r) (bgcY (bgcPre r)) = false
  imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false
  engine : sideInput r 14 = 8
  near : window (sideInput r) = true
  branch : Branch8 (sideInput r) cart k

theorem GuardOn.agree {r u : Ram} {k : UInt8} (h : GuardOn r k) (ha : AgM r u) (sz : r 0x754 ≤ 1) :
    GuardOn u k := by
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
    (m _ (by decide)).symm.trans h.engine,w.symm.trans h.near,branch8_agree h.branch m e (bgcY_lt _) (sideEB r) ?_⟩
  rw [romB_cart]; exact fun _ => rfl

theorem body_grab {s : Plain} (code : Code Slice.rom s) (ram : Ram) (sp k : UInt8) (g : GuardOn ram k)
    (same : AgM (sideInput ram) (bgFootRam sp s.prg ram))
    (a x y p : UInt8) (cyc : UInt64) (hI : (p &&& 4 == 0) = false) :
    Reach 0xB15D (40 + (20 + (400 + 622))) ⟨⟨0xDC64,a,x,y,sp,p⟩,ram,s.prg,cyc,false⟩
      (fun u => Frame sp s.prg u ∧ u.regs.pc = 0xDEBC ∧ ∃ q, (∀ i, sideScratch sp i = false → q i = bgFootRam sp s.prg ram i) ∧
        q 6 = column cart (sideInput ram) k ∧ u.ram = result sp (arm q)) := by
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
  rw [← col_agree same eb hP]
  exact side_run_grab sp _ prg h1code htcode hbcode hbacode h3code h4code
    (pole_code code) (pole_code code) (pole_code code) (pole_code code) (pole_code code) heb
    ((same _ (by decide)).symm.trans g.engine) (by rw [← g.near]; unfold window; rw [same _ m86])
    _ _ _ p3 _ hI3 k (branch8_agree g.branch same eb (bgcY_lt _) (sideEB ram) hP)

set_option linter.unusedVariables false in
theorem rts_BC_F7 (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDEBC) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5EBC = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDEBC, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDEBC, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

theorem on_input_push {r : Ram} {k : UInt8} (g : GuardOn r k) (sz : r 0x754 ≤ 1)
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

theorem on_foot {s : Plain} (code : Code Slice.rom s) {r : Ram} {k : UInt8} (g : GuardOn r k) {i : UInt16} (hi : bgcOut i = false) :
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

def PostGrab (r prg : Ram) (k : UInt8) (v : Plain) : Prop :=
  Frame 0xF7 prg v ∧ v.regs.pc = 0xB15D ∧ ∀ i, bgcOut i = false → v.ram i = grabbed r k i

/-- **`PlayerBGCollision` in which he takes hold of the pole.** -/
theorem plain_grab (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A)
    (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false)
    {k : UInt8} (g : GuardOn s.ram k) (sz : s.ram 0x754 ≤ 1) :
    PostGrab s.ram s.prg k ((CPU.runTo 0xB15D 1210).run s).2 := by
  have path : Reach 0xB15D (5 + (1082 + 5)) s (PostGrab s.ram s.prg k) := by
    have ha : AgM s.ram (pushB s.ram) := fun _ m => (pushB_agree s.ram _ m).symm
    have pushed := g.agree ha sz
    have ag : AgM (sideInput (pushB s.ram)) (bgFootRam 0xF5 s.prg (pushB s.ram)) :=
      fun i m => on_foot code pushed (mcell_out m)
    have jsr : Reach 0xB15D 5 s (fun u => ∃ a x y p c, u =
        ⟨⟨0xDC64,a,x,y,0xF5,p⟩,pushB s.ram,s.prg,c,false⟩ ∧ (p &&& 4 == 0) = false) := by
      intro m
      obtain ⟨j,a,x,y,p,c,e,i⟩ := jsr_call 0xB15D (fun a h e => by subst a; revert h; decide)
        m s.regs.a s.regs.x s.regs.y s.regs.p s.ram s.prg s.cyc false (pole_code code) irq
      rw [←pc,←sp,←ok] at e
      exact ⟨j,_,e,a,x,y,p,c,by rw [ok],i⟩
    refine Reach.trans jsr ?_
    rintro _ ⟨a,x,y,p,c,rfl,i⟩
    refine Reach.trans (body_grab code _ _ _ pushed ag a x y p c i) ?_
    rintro ⟨⟨pc1,a1,x1,y1,s1,p1⟩,ram1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,site,q,keep,six,mem⟩
    dsimp only at hb hpr hs hi site mem
    subst bad1 prg1 s1 pc1 ram1
    have stk (j : UInt16) (hj : j = 0x1F6 ∨ j = 0x1F7) : result 0xF5 (arm q) j = pushB s.ram j := by
      have a : result 0xF5 (arm q) j = q j := by rcases hj with rfl|rfl <;> rfl
      rw [a,keep j (by rcases hj with rfl|rfl <;> decide),bgFootRam_eq,footStack _ _ _ hj,
        bgcPre_other _ (by rcases hj with rfl|rfl <;> decide) (by rcases hj with rfl|rfl <;> decide)]
    have byte : CodeAt s.prg 0x5EBC [0x60] := pole_code code
    intro m
    obtain ⟨j,aa,xx,yy,pp,cc,e,irq⟩ := rts_BC_F7 0xB15D (fun a h e => by subst a; revert h; decide)
      m a1 x1 y1 p1 _ s.prg cyc1 false byte.1 (stk _ (.inl rfl)) (stk _ (.inr rfl)) hi
    refine ⟨j,_,e,⟨rfl,rfl,rfl,irq⟩,rfl,fun i hi => ?_⟩
    have all (j : UInt16) (hj : bgcOut j = false) : q j = sideInput s.ram j := by
      rw [keep j (off_outside j hj).1,← on_foot code pushed hj,← on_input_push g sz hj]
    have addr : q 6 = column cart (sideInput s.ram) k := by
      rw [six]
      refine col_agree (fun i m => (on_input_push g sz (mcell_out m))) ?_ (by rw [romB_cart]; exact fun _ => rfl) k
      rw [sideEB,sideEB,bgcY_agree (bgcPre_agree ha)]
    show result 0xF5 (arm q) i = _
    rw [result_eq all hi,addr]; rfl
  obtain ⟨j,v,eq,post⟩ := path 118
  rw [Slice.runTo_at 0xB15D _ v post.2.1] at eq
  rw [eq]; exact post

#print axioms plain_grab
end Smb.Sim.SideClimb.Grab
