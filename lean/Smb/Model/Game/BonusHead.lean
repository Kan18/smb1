import Smb.Model.Game.BonusHeadPath

namespace Smb.Model.Game.BonusHead
open Smb Smb.Routine Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Sim Smb.Sim.Bgc Smb.Model.Game.BonusHead.Rom Smb.Routine.BonusHandleCoin
open Smb.Routine.BonusGiveCoin Smb.Routine.FlagTally Smb.Routine.BonusCoinPath

/-- One actual cartridge call including its JSR and RTS. -/
def run (r : Ram) (a x y p : UInt8) (cyc : UInt64) (fuel : Nat := 760) (prg : Ram := rom) : Plain :=
  ((CPU.runTo 0xB15D fuel).run (⟨⟨0xB15A,a,x,y,0xF7,p⟩, r, prg, cyc, false⟩ : Plain)).2

def applyHead (r : Ram) (fuel : Nat := 760) : Ram := (run r 0 0 0 0x24 0 fuel).ram

private theorem push_room {r : Ram} (h : HeadRoom r) : HeadRoom (pushB r) := by
  obtain ⟨m,t⟩ := projections_agree (pushB_agree r)
  exact ⟨h.enabled,h.engine,h.dry,h.small,h.crouch,h.page,h.ypage,h.low,h.high,h.vram,h.player,
    by rw [m,t]; exact h.coin⟩

private theorem go {r : Ram} (h : HeadRoom r) : bgcGo r = true := by
  simp [bgcGo,bgcEnter,h.enabled,h.engine,h.ypage,h.high]

private theorem low_mask (i : UInt16) (lo : i < 0x8000) : i &&& 0x7FFF = i := by
  revert lo; bv_decide

private theorem rom_byte {P : Ram} (image : PrgEq P rom) (i : UInt16) (lo : i < 0x8000)
    {b : UInt8} (eq : rom i = b) : P i = b := by
  have hi := image i
  rw [low_mask i lo] at hi
  exact hi.trans eq

private theorem code_image {P : Ram} (image : PrgEq P rom) {o : UInt16} {bs : List UInt8}
    (lo : o.toNat + bs.length ≤ 0x8000) (code : CodeAt rom o bs) : CodeAt P o bs := by
  induction bs generalizing o with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := code
    simp only [List.length_cons] at lo
    refine ⟨rom_byte image o (by rw [UInt16.lt_iff_toNat_lt]; simp only [UInt16.reduceToNat]; omega) first,
      ih ?_ rest⟩
    simp only [UInt16.toNat_add, UInt16.reduceToNat]; omega

private theorem hit_image {P : Ram} (image : PrgEq P rom) {r : Ram} (h : HeadRoom r) :
    headCoin P (bgRam r) (bgY r) = true := (headCoin_prg image _ _).trans (hit r h)

private theorem addr_image {P : Ram} (image : PrgEq P rom) (r : Ram) (x k : UInt8) :
    bbAddr P r x k = bbAddr rom r x k := by
  simp only [bbAddr,bbLo,bbRow,bbColumn,bbXSum,bbXAdd_prg image,bbYAdd_prg image]

private theorem erased {P : Ram} (image : PrgEq P rom) {r : Ram} (h : HeadRoom r) :
    erAddr (headCoinRam 0xF5 r P) = headCell r := by
  have table : P 0x5F8B = 0x10 ∧ P 0x5F8C = 0x61 ∧ P 0x5F8D = 0x88 ∧ P 0x5F8E = 0xC4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact rom_byte image _ (by decide) (by native_decide)
  obtain ⟨_,two,six,seven⟩ := headPart_coin (bgY r) 0xF5 (bgRam r) P table (hit_image image h)
  unfold erAddr headCoinRam
  rw [two,six,seven]
  change bbAddr P (bgRam r) 0 (bbOffset P (bgY r)) = _
  rw [addr_image image, bbOffset_prg image, size h, address _ (by rw [Bgc.bgRam_eq, bgcPre_other _ (by decide) (by decide)]; exact h.page)]
  simp [headCell,Bgc.bgRam_eq,bgcPre]

set_option maxRecDepth 12000 in
private theorem body {P : Ram} (image : PrgEq P rom) {r : Ram} (h : HeadRoom r) (a x y p : UInt8) (cyc : UInt64)
    (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 750 ⟨⟨0xDC64,a,x,y,0xF5,p⟩,r,P,cyc,false⟩
      (HcPost 0xF5 (headCoinRam 0xF5 r P) P) := by
  apply bgHeadCoin
  · intro a ha eq; subst a; revert ha; decide
  all_goals first
    | exact code_image image (by decide) (codeAt_of_matches _ _ _ (by native_decide))
    | exact h.vram
    | exact h.player
    | exact hit_image image h
    | exact irq
    | exact (by rw [Bgc.bgPre_pc_eq, go h]; rfl)
    | exact (by rw [erased image h]; exact headCell_range _ h)
    | decide

private theorem push_buffer (r : Ram) (i : UInt16) (h : inBuf i = true) : pushB r i = r i := by
  apply pushB_other; revert h; simp only [inBuf,bgcOut]; bv_decide

/-- The old handler's RTS preserves the RAM and returns to the actual caller. -/
private theorem return_coin {P : Ram} (image : PrgEq P rom) {u : Plain} (f : Frame 0xF5 P u) (pc : u.regs.pc = 0xBC48)
    (lo : u.ram 0x1F6 = 0x5C) (hi : u.ram 0x1F7 = 0xB1) :
    Reach 0xB15D 5 u (fun v => v.regs.pc = 0xB15D ∧ v.regs.s = 0xF7 ∧ v.bad = false ∧ v.ram = u.ram) := by
  obtain ⟨⟨pc',a,x,y,sp,p⟩,r,prg,c,bad⟩ := u
  obtain ⟨hb,hpr,hs,hI⟩ := f
  dsimp only at hb hpr hs hI pc lo hi
  subst bad prg sp pc'
  intro m
  obtain ⟨j,aa,xx,yy,pp,cc,e,_⟩ := rts_coin 0xB15D
    (fun _ _ e => by subst_vars; contradiction) m a x y p r P c false (rom_byte image _ (by decide) (by native_decide)) lo hi hI
  exact ⟨j,_,e,rfl,rfl,rfl,rfl⟩

def Cells (r out : Ram) : Prop :=
  tR out = cColl (c1 (tR r)) ∧ ∀ i, inBuf i = true → out i = if i = headCell r then 0 else r i

private theorem observation {P : Ram} (image : PrgEq P rom) {r : Ram} (h : HeadRoom r) {u : Plain}
    (post : HcPost 0xF5 (headCoinRam 0xF5 r P) P u) : Cells r u.ram := by
  obtain ⟨_,zero,motion,keep⟩ := bgHeadCoin_cells (p := 4) (by decide)
    (code_image image (by decide) (codeAt_of_matches _ _ _ (by native_decide))) (hit_image image h)
    (by rw [erased image h]; exact headCell_range _ h) post
  rw [erased image h] at zero keep
  refine ⟨(tR_congr motion).trans (prologue r h), ?_⟩
  intro i buf
  split
  · next eq => rw [eq]; exact zero
  · next ne => exact (keep i buf ne).trans (pro_keep r i buf)

private theorem stack_keep {P : Ram} (image : PrgEq P rom) {r : Ram} (h : HeadRoom r) {u : Plain}
    (post : HcPost 0xF5 (headCoinRam 0xF5 r P) P u) (i : UInt16)
    (caller : callerByte i = true) (s : i ≠ 0x1D) (c : i ≠ 0x490) : u.ram i = r i := by
  have keep := coin_caller_kept (engine := false) (by rw [erased image h]; exact headCell_range r h) post
  rw [keep i caller, headCoinRam, head_caller_kept (bgY r) (bgRam r) P i caller,
    Bgc.bgRam_eq, bgcPre_other r s c]

private theorem from_jsr {P : Ram} (image : PrgEq P rom) (r : Ram) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 5 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (fun t => ∃ a' x' y' p' c', t = ⟨⟨0xDC64,a',x',y',0xF5,p'⟩,pushB r,P,c',false⟩ ∧ (p' &&& 4 == 0) = false) := by
  intro m
  obtain ⟨j,a',x',y',p',c',e,h⟩ := jsr_call 0xB15D (fun _ _ eq => by subst_vars; contradiction)
    m a x y p r P cyc false (code_image image (by decide) (codeAt_of_matches _ _ _ (by native_decide))) irq
  exact ⟨j,_,e,a',x',y',p',c',rfl,h⟩

private theorem unpush {r out : Ram} (h : Cells (pushB r) out) : Cells r out := by
  obtain ⟨motion,buf⟩ := h
  rw [(projections_agree (pushB_agree r)).2] at motion
  refine ⟨motion,fun i hi => ?_⟩
  rw [buf i hi, push_buffer r i hi]
  rfl

private theorem call_path {P : Ram} (image : PrgEq P rom) (r : Ram) (h : HeadRoom r) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 760 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (fun v => v.regs.pc = 0xB15D ∧ v.regs.s = 0xF7 ∧ v.bad = false ∧ Cells r v.ram) := by
  have H := push_room h
  apply Reach.trans (K2 := 755) (from_jsr image r a x y p cyc irq)
  rintro _ ⟨a',x',y',p',c',rfl,irq'⟩
  apply Reach.trans (K2 := 5) (body image H a' x' y' p' c' irq')
  intro u post
  have lo : u.ram 0x1F6 = 0x5C := stack_keep image H post _ (by decide) (by decide) (by decide)
  have hi : u.ram 0x1F7 = 0xB1 := stack_keep image H post _ (by decide) (by decide) (by decide)
  apply (return_coin image post.1 post.2.1 lo hi).imp
  rintro v ⟨pc,s,b,eq⟩
  exact ⟨pc,s,b,eq.symm ▸ unpush (observation image H post)⟩

def Returned (r : Ram) (v : Plain) : Prop :=
  v.regs.pc = 0xB15D ∧ v.regs.s = 0xF7 ∧ v.bad = false ∧ Cells r v.ram

private theorem atStop (P : Ram) (r : Ram) (a x y p : UInt8) (cyc : UInt64) (fuel : Nat)
    (h : Reach 0xB15D fuel ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩ (Returned r)) :
    Returned r (run r a x y p cyc fuel P) := by
  obtain ⟨j,v,e,post⟩ := h 0
  rw [Nat.zero_add, Smb.Slice.runTo_at 0xB15D _ v post.1] at e
  unfold run
  rw [e]
  exact post

/-- Every qualifying cartridge call returns cleanly with the old head-coin motion
and exactly one cell erased. -/
theorem cartridge_image {P : Ram} (image : PrgEq P rom) (r : Ram) (h : HeadRoom r) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Returned r (run r a x y p cyc 760 P) :=
  atStop P r a x y p cyc 760 (call_path image r h a x y p cyc irq)

theorem cartridge (r : Ram) (h : HeadRoom r) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Returned r (run r a x y p cyc) :=
  cartridge_image (fun _ => rfl) r h a x y p cyc irq

#print axioms cartridge
end Smb.Model.Game.BonusHead
