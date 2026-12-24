import Smb.Model.Game.RoomContactSide
import Smb.Model.Game.BonusSideStage

/-! Ordinary collision on the actual stack. Adapted from old Routine/BonusL1
(feetV_some, afterHead_saved) and current BonusFootCall, BonusSideCall,
BonusSideCertificate. The three ordinary RTS sites use Sim/Bgc/Call. -/
namespace Smb.Model.Game.RoomContact
set_option maxRecDepth 12000
open Smb Smb.Sim Smb.Sim.Bgc Smb.Routine Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom Smb.Model.Game.BonusFoot
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin

structure Ordinary (B : Map) (t : T) : Prop extends NormalFeet B t where
  scan : ∀ u, feet B t = some u → ∀ c d, side B u = some (c,d) →
    coinT c = false ∧ ¬ pipeCond u c ∧ climbT c = false ∧ c ≠ 0x67 ∧ c ≠ 0x68 ∧ c ≠ 0xFF

def Quiet (r : Ram) := Ordinary (bufMapOf r) (t3 (bufMapOf r) (tR r))

theorem feetV_some {d : Bool} {t t4 : T} {l r : UInt8}
    (hnc : (coinT l || (l == 0 && coinT r)) = false) (hC5 : (bif l == 0 then r else l) ≠ 0xC5)
    (hp : ¬ (l = 0x10 ∧ r = 0x11)) (h : feetV d t l r = some t4) :
    t4.pos = t.pos ∧ t4.s.v = t.s.v ∧ t4.s.y ≤ t.s.y := by
  rw [feetV_rom d t l r hnc hC5 hp] at h
  split at h
  · split at h
    · cases h; refine ⟨rfl, rfl, ?_⟩; show t.s.y &&& 0xF0 ≤ t.s.y; bv_decide
    · cases h
  · cases h; exact ⟨rfl, rfl, UInt8.le_refl _⟩

private theorem feet_down (d : Bool) (t : T) (l r : UInt8) (noPipe : ¬ (l = 16 ∧ r = 17)) :
    feetV d t l r = feetV false t l r := by
  have b : (d && r == 17 && l == 16) = false := by
    apply Bool.eq_false_iff.mpr; intro yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes; exact noPipe ⟨yes.2,yes.1.2⟩
  simp only [feetV,b,Bool.false_and,Bool.false_eq_true,ite_false]

theorem ordinary_motion {r} (h : Start r) (fs : NormalFeet (bufMapOf r) (t3 (bufMapOf r) (tR r))) (down : Bool) :
    Routine.BonusBG.collideF (bufMapOf r) down (tR r) = Routine.BonusMapKeep.body (bufMapOf r) false (t3 (bufMapOf r) (tR r)) := by
  let p := tR r
  let B := bufMapOf r
  let q := c1 p
  have same : q.yh = p.yh ∧ q.s.y = p.s.y ∧ q.pos = p.pos := by
    dsimp only [q,c1]; split <;> exact ⟨rfl,rfl,rfl⟩
  have yp : q.yh = 1 := same.1.trans h.ypage
  have hi : q.s.y < 207 := same.2.1 ▸ h.high
  have head : ((cColl q).s.y ≥ 16 && coinT (tileAt B (cColl q) 8 18)) = false := by
    rw [Routine.BonusBG.tileAt_congr B (t := p) (t' := cColl q) same.2.2 same.2.1]
    change (q.s.y ≥ 16 && _) = false
    rw [same.2.1]; exact old_head_miss h
  change (if q.yh != 1 then q else if q.s.y ≥ 207 then cColl q else Routine.BonusBG.coreF B down (cColl q)) = _
  simp only [yp,bne_self_eq_false,Bool.false_eq_true,ite_false,UInt8.not_le.mpr hi,
    Routine.BonusBG.coreF,head]
  let t := t3 B p
  change (if footTakes B t then t else BonusMapKeep.body B down t) = BonusMapKeep.body B false t
  have miss : footTakes B t = false := fs.miss
  rw [ite_eq_right (Bool.eq_false_iff.mp miss)]
  unfold BonusMapKeep.body
  rw [feet_down down t (tileAt B t 3 32) (tileAt B t 12 32) fs.noPipe]

def Returned (P r : Ram) (motion : T) (u : Plain) : Prop :=
  Frame 0xF5 P u ∧ (u.regs.pc = 0xDF8A ∨ u.regs.pc = 0xDD9B ∨ u.regs.pc = 0xDE02) ∧
  tR u.ram = motion ∧ (∀ i, 0x500 ≤ i → i ≤ 0x69F → u.ram i = r i) ∧ CallerKept r u.ram

private theorem tail {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r)
    (spring : r 0x70E = 0) {t : T} (fs : Ordinary (bufMapOf r) t)
    (speed : t.s.v ≠ 128) (high : t.s.y < 207) (pg : t.pos >>> 16 = 0)
    (v : Plain) (hv : HeadPost 0xF5 r P t r v) (exactRam : v.ram = headCoinRam 0xF5 r P) :
    Reach 0xB15D (280 + 522) v
      (Returned P r (BonusMapKeep.body (bufMapOf r) false t)) := by
  have saved := prefix_saved exactRam
  apply Reach.trans (l1FootRest_saved 0xB15D (fun a ha e => by subst a; revert ha; decide) 0xF5 r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (rom_byte image _ (by decide) (by native_decide)) (pickup_code image)
    h.page spring false t r high speed fs.miss fs.noAxe fs.noSpring1 fs.noSpring2 fs.noPipe v hv)
  rintro w ⟨⟨frame,blocks,(⟨pc,stops,moved⟩|⟨pc,someU,eb,vr,keep⟩)⟩,kept⟩
  · apply reach_of'
    refine ⟨frame,.inl pc,?_,blocks,fun i hi => (kept rfl i hi).trans (saved i hi)⟩
    unfold BonusMapKeep.body
    rw [stops]; exact moved
  · have fe : feet (bufMapOf r) t = some (tR w.ram) := someU
    obtain ⟨pos,vel,y⟩ := feetV_some fs.miss fs.noAxe fs.noPipe someU
    have pre : SidePre 0xF5 r P (tR w.ram) r w := ⟨frame,pc,rfl,eb,blocks,keep⟩
    apply (l1SidePlain_saved 0xB15D (fun a ha e => by subst a; revert ha; decide) 0xF5 r P
      (pickup_code image) (pickup_code image) (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image) (pickup_code image) (tR w.ram) r
      (UInt8.lt_of_le_of_lt y high) (by rw [pos,pg]) w pre (pickup_code image) (pickup_code image)
      (by rw [vel]; exact speed) (fs.scan _ fe)).imp
    rintro z ⟨sideKeep,fr,pc',mv,unchanged⟩
    refine ⟨fr,.inr pc',?_,unchanged,
      fun i hi => (sideKeep rfl i hi).trans ((kept rfl i hi).trans (saved i hi))⟩
    unfold BonusMapKeep.body
    rw [someU]; exact mv

private theorem enter {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 5 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (fun u => ∃ a' x' y' p' c', u = ⟨⟨0xDC64,a',x',y',0xF5,p'⟩,pushB r,P,c',false⟩ ∧ (p' &&& 4 == 0) = false) := by
  intro m
  obtain ⟨j,a',x',y',p',c',e,h⟩ := jsr_call 0xB15D (fun _ _ eq => by subst_vars; contradiction)
    m a x y p r P cyc false (pickup_code image) irq
  exact ⟨j,_,e,a',x',y',p',c',rfl,h⟩

def Post (r : Ram) (motion : T) (v : Plain) : Prop :=
  v.regs.pc = 0xB15D ∧ v.bad = false ∧ v.regs.s = 0xF7 ∧ tR v.ram = motion ∧ bufMapOf v.ram = bufMapOf r

private theorem leave {P : Ram} (image : PrgEq P BonusHead.rom) {u : Plain} {r : Ram} {motion}
    (h : Returned P (pushB r) motion u) : Reach 0xB15D 5 u (Post r motion) := by
  obtain ⟨frame, pc, moved, blocks, saved⟩ := h
  have lo : u.ram 0x1F6 = 0x5C := saved _ (by decide)
  have hi : u.ram 0x1F7 = 0xB1 := saved _ (by decide)
  have map : bufMapOf u.ram = bufMapOf r := (bufMapOf_congr blocks).trans (projections_agree (pushB_agree r)).1
  obtain ⟨⟨addr,a,x,y,sp,p⟩,ram,prg,cyc,bad⟩ := u
  obtain ⟨b,prgEq,s,irq⟩ := frame
  dsimp only at b prgEq s irq pc lo hi
  subst bad prg sp
  intro m
  rcases pc with rfl|rfl|rfl
  · obtain ⟨j,a',x',y',p',c',e,_⟩ := rts_imp 0xB15D (fun _ _ e => by subst_vars; contradiction)
      m a x y p ram P cyc false (rom_byte image _ (by decide) (by native_decide)) lo hi irq
    exact ⟨j,_,e,rfl,rfl,rfl,moved,map⟩
  · obtain ⟨j,a',x',y',p',c',e,_⟩ := rts_side1 0xB15D (fun _ _ e => by subst_vars; contradiction)
      m a x y p ram P cyc false (rom_byte image _ (by decide) (by native_decide)) lo hi irq
    exact ⟨j,_,e,rfl,rfl,rfl,moved,map⟩
  · obtain ⟨j,a',x',y',p',c',e,_⟩ := rts_side2 0xB15D (fun _ _ e => by subst_vars; contradiction)
      m a x y p ram P cyc false (rom_byte image _ (by decide) (by native_decide)) lo hi irq
    exact ⟨j,_,e,rfl,rfl,rfl,moved,map⟩

theorem page_zero {r : Ram} (h : Start r) :
    (t3 (bufMapOf r) (tR r)).pos >>> 16 = 0 := by
  rw [(t3_height _ _).2]
  simp only [tR,h.page]
  bv_decide

/-- Exact unmodified buffer and faithful motion for either Down bit.
The instruction budget bounds runTo, not the elapsed cycles. -/
theorem cartridge {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (start : Start r)
    (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128) (fs : Quiet r) (down : Bool)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Post r (BonusBG.collideF (bufMapOf r) down (tR r)) (run r a x y p cyc 992 P) := by
  let R := pushB r
  have agree : AgreeM R r := pushB_agree r
  have h : Start R := start_agree agree start start.vram
  obtain ⟨map,motion⟩ := projections_agree agree
  have ordinary : Quiet R := by unfold Quiet; rw [map,motion]; exact fs
  have vel : (t3 (bufMapOf R) (tR R)).s.v ≠ 128 := by rw [t3_speed,motion]; exact speed
  have hi : (t3 (bufMapOf R) (tR R)).s.y < 207 := by rw [(t3_height _ _).1]; exact h.high
  rw [←map,←motion,ordinary_motion h ordinary.toNormalFeet]
  have path : Reach 0xB15D (5 + (180 + (802 + 5))) ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (Post r (BonusMapKeep.body (bufMapOf R) false (t3 (bufMapOf R) (tR R)))) := by
    apply Reach.trans (enter image r a x y p cyc irq)
    rintro _ ⟨aa,xx,yy,pp,cc,rfl,ii⟩
    have headPath := l1HeadNone_ram 0xB15D (fun a ha eq => by subst a; revert ha; decide) 0xF5 R P
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) h.enabled h.engine h.dry h.small h.crouch h.page h.ypage
      h.high h.area ((headCoin_prg image _ _).trans h.noHeadCoin) ((headHit_prg image _ _).trans h.noBrickHit) aa xx yy pp cc ii
    rw [pre_motion h] at headPath
    apply Reach.trans headPath
    rintro u ⟨hu,h300,ram⟩
    apply Reach.trans (tail image h spring ordinary vel hi (page_zero h) u hu ram)
    exact fun v post => leave image post
  obtain ⟨j,v,e,post⟩ := path 0
  rw [Nat.zero_add,Smb.Slice.runTo_at 0xB15D _ v post.1] at e
  unfold BonusHead.run
  change ((CPU.runTo (σ := Plain) 0xB15D 992).run ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩).2 = v at e
  rw [e]; exact post

#print axioms cartridge
end Smb.Model.Game.RoomContact
