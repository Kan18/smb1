import Smb.Model.Game.BonusSideReturn

/-! Level-independent side-pipe mechanics. Adapted from old
Routine/BonusL1Side.l1SidePipe_saved, using the ported BonusSideBG
summaries directly. The ROM branch uses the selected probe, with no
assumption on the area, page, size, tile layout or destination. -/
namespace Smb.Model.Game.RoomFire
open Smb Smb.Movement Smb.Model.Play Smb.Routine Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG Smb.Routine.FlagTally
open Smb.Routine.BonusMapKeep (sides)
open Smb.Model.Game.BonusCoinLink (bufMapOf tR)

def Selected (s : Ram) : Prop :=
  sideHitProbe cart s ≠ 0 ∧ pipeEntry s (sideTile cart s (sideHitProbe cart s)) = true

/-- From the selected contact through the side-pipe RTS. In particular the
timer is stale when the low X nibble is zero. No destination is inferred. -/
def SidePost (s : Ram) (sp : UInt8) (v : Plain) (P : Ram := cart) : Prop :=
  Frame sp P v ∧ v.regs.pc = 0xDDFE ∧ v.ram 0x0E = 2 ∧ v.ram 0x6DE = PipeTrans.sideTimer s ∧
  ∀ i, sideScratch sp i = false → i ≠ 0x0E → i ≠ 0x6DE → i ≠ 0x3C4 → i ≠ 0xFF → v.ram i = s i

private theorem stack {sp : UInt8} {i : UInt16} (h : sideScratch sp i = false) :
    i ≠ stackAt sp 0 ∧ i ≠ stackAt sp 255 ∧ i ≠ stackAt sp 254 ∧ i ≠ stackAt sp 253 := by
  simp only [sideScratch,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at h
  exact ⟨h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2⟩

private theorem fixedScratch (sp : UInt8) :
    sideScratch sp 0x0E = false ∧ sideScratch sp 0x1D = false ∧ sideScratch sp 0x33 = false ∧
    sideScratch sp 0x86 = false ∧ sideScratch sp 0x71A = false ∧ sideScratch sp 0x6DE = false := by
  simp only [sideScratch,stackAt]; bv_decide

set_option maxRecDepth 10000 in
theorem selected_rom_image {P : Ram} (image : Sim.Bgc.PrgEq P cart) (s : Ram) (a x y sp p : UInt8) (cyc : UInt64)
    (irq : (p &&& 4 == 0) = false) (eng : s 0x0E = 8) (box : s 0xEB < 22) (hit : Selected s) :
    Reach 0xB15D (422 + (60 + 30)) ⟨⟨0xDD5E,a,x,y,sp,p⟩,s,P,cyc,false⟩ (fun v => SidePost s sp v P) := by
  have same : sideHitProbe P s = sideHitProbe cart s := by
    simp only [sideHitProbe,Routine.sideTile,Sim.Bgc.bbTile_prg image]
  have nz : sideHitProbe P s ≠ 0 := by rw [same]; exact hit.1
  have pipe : pipeEntry s (sideTile P s (sideHitProbe P s)) = true := by
    rw [same]
    unfold Routine.sideTile
    rw [Sim.Bgc.bbTile_prg image]
    exact hit.2
  simp only [pipeEntry,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pipe
  obtain ⟨⟨st,face⟩,tile⟩ := pipe
  obtain ⟨ke,ks,kf,kx,kp,kt⟩ := fixedScratch sp
  refine Reach.trans (sideScan 0xB15D (fun a h eq => by subst a; revert h; decide) sp s P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    box a x y p cyc irq) ?_
  rintro ⟨⟨pc1,a1,x1,y1,s1,p1⟩,r1,prg1,cyc1,bad1⟩ ⟨⟨hb,hpr,hs,hi⟩,hk,_,fin⟩
  obtain ⟨pc,acc,_⟩ := fin nz
  dsimp only at hb hpr hs hi pc acc
  subst hb pc acc s1 prg1
  refine Reach.trans (P := ToPipePost sp r1 P) (K1 := 60) (K2 := 30)
    (fun m => csmToPipe 0xB15D (fun a h eq => by subst a; revert h; decide) m _ x1 y1 sp p1 r1 P cyc1
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      hi tile ((hk _ ks).trans st) ((hk _ kf).trans face)) ?_
  rintro ⟨⟨pc2,a2,x2,y2,s2,p2⟩,r2,prg2,cyc2,bad2⟩ ⟨hb,hpr,hs,hi,pc,fr⟩
  dsimp only at hb hpr hs hi pc
  subst hb pc s2 prg2
  have same (i : UInt16) (h : sideScratch sp i = false) : r2 i = s i := by
    obtain ⟨a,b,c,d⟩ := stack h
    exact (fr i a b c d).trans (hk i h)
  have timer : PipeTrans.sideTimer r2 = PipeTrans.sideTimer s := by
    unfold PipeTrans.sideTimer
    rw [same _ kx,same _ kp,same _ kt]
  refine (show Reach 0xB15D 30 _ _ from fun m =>
    pipeDwnS 0xB15D (fun a h eq => by subst a; revert h; decide) m a2 x2 y2 sp p2 r2 P cyc2
      (pickup_code image) hi ((same _ ke).trans eng)).imp ?_
  rintro v ⟨hb,hpr,hs,hi,pc,out,tim,keep⟩
  exact ⟨⟨hb,hpr,hs,hi⟩,pc,out,tim.trans timer,fun i h a b c d => (keep i a b c d).trans (same i h)⟩

set_option maxRecDepth 10000 in
theorem selected_rom (s : Ram) (a x y sp p : UInt8) (cyc : UInt64)
    (irq : (p &&& 4 == 0) = false) (eng : s 0x0E = 8) (box : s 0xEB < 22) (hit : Selected s) :
    Reach 0xB15D (422 + (60 + 30)) ⟨⟨0xDD5E,a,x,y,sp,p⟩,s,cart,cyc,false⟩ (SidePost s sp) :=
  selected_rom_image (fun _ => rfl) s a x y sp p cyc irq eng box hit

theorem pipe_event {u : T} {c d : UInt8} (pipe : BonusFoot.pipeCond u c) : (sideHit u c d).evt = 1 := by
  obtain ⟨st,f,tile⟩ := pipe
  have keep (t : T) : (impede t d).evt = t.evt := by unfold impede; split <;> (try split) <;> rfl
  rcases tile with rfl|rfl <;> simp [sideHit,st,f,climbT,coinT,tbl5,tgroup,keep]

theorem selected_event {u : T} {L R c d : UInt8} (high : u.s.y < 207)
    (scan : BonusFoot.sideAct u L R = some (c,d)) (pipe : BonusFoot.pipeCond u c) :
    (sides u L R).evt = 1 := by
  rw [BonusFoot.sides_small _ _ _ high,scan]
  exact pipe_event pipe

/-- The page-zero buffer projection and small-player sensor offsets make
the selected cartridge probe the acting faithful probe, on any map. -/
theorem selected_small {s : Ram} (hit : Selected s) (pg : s 0x6D = 0) (box : s 0xEB = 14)
    (high : s 0xCE < 207) :
    (sides (tR s) (tileAt (bufMapOf s) (tR s) 2 24) (tileAt (bufMapOf s) (tR s) 13 24)).evt = 1 := by
  obtain ⟨nz,pipe⟩ := hit
  have scan := ((BonusFoot.scan_model (prg := cart)
    (codeAt_of_matches _ _ _ (by native_decide)) (codeAt_of_matches _ _ _ (by native_decide)) s pg box high).2 nz).1
  simp only [pipeEntry,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at pipe
  exact selected_event high scan ⟨pipe.1.1,pipe.1.2,pipe.2⟩

private theorem runs (h : UInt8) (a b : Bool) (l r : UInt8) :
    let k := shpF h a l b r
    k ≠ 0 → ((k = 3 ∨ k = 5) ∧ 32 ≤ h ∧ h < 228) ∨ ((k = 4 ∨ k = 6) ∧ 8 ≤ h ∧ h < 208) := by
  simp only [shpF,bne]; bv_decide

/-- The selected pipe falsifies the conservative exclusion. The reverse
direction needs a separate map argument because a prior probe may win. -/
theorem Selected.touch {s : Ram} (h : Selected s) : noSidePipeEntry cart s = false := by
  obtain ⟨nz,hit⟩ := h
  have hs := runs (s 0xCE) (upperHit (sideTile cart s 3)) (upperHit (sideTile cart s 5))
    (sideTile cart s 4) (sideTile cart s 6)
  rw [← shp_def] at hs
  rcases hs nz with ⟨e|e,lo,hi⟩|⟨e|e,lo,hi⟩
  all_goals rw [e] at hit
  all_goals simp [noSidePipeEntry,upperProbes,lowerProbes,lo,hi,hit]

open Smb.Sim.Bgc (bgcPre_other)

def probes (r : Ram) := bgcSideRam (bgcPre r) (bgcY (bgcPre r))

/-- Sufficient active-probe test for the small, page-zero projection.
This does not assert that the ROM took this exit on an arbitrary map. -/
structure Trigger (r : Ram) : Prop where
  go : bgcGo r = true
  page : r 0x6D = 0
  box : bgcY (bgcPre r) = 2
  spring : r 0x70E = 0
  touch : noSidePipeEntry cart (probes r) = false

theorem contact {s : Ram} (hit : noSidePipeEntry cart s = false) :
    s 0x1D = 0 ∧ s 0x33 = 1 ∧ 8 ≤ s 0xCE ∧
    ∃ i ∈ ([3,4,5,6] : List UInt8), sideTile cart s i = 108 ∨ sideTile cart s i = 31 := by
  simp only [noSidePipeEntry,Bool.and_eq_false_iff,Bool.or_eq_false_iff,Bool.not_eq_false',
    upperProbes,lowerProbes,Bool.and_eq_true,decide_eq_true_eq,pipeEntry,beq_iff_eq,Bool.or_eq_true] at hit
  rcases hit with ⟨⟨lo,_⟩,⟨⟨st,f⟩,tile⟩|⟨⟨st,f⟩,tile⟩⟩|⟨⟨lo,_⟩,⟨⟨st,f⟩,tile⟩|⟨⟨st,f⟩,tile⟩⟩
  · exact ⟨st,f,UInt8.le_trans (by decide) lo,3,by decide,tile⟩
  · exact ⟨st,f,UInt8.le_trans (by decide) lo,5,by decide,tile⟩
  · exact ⟨st,f,lo,4,by decide,tile⟩
  · exact ⟨st,f,lo,6,by decide,tile⟩

theorem Trigger.landed {r : Ram} (h : Trigger r) : lands cart (bgcPre r) 2 = true := by
  have st := (contact h.touch).1
  have spring : springHold cart (bgcPre r) 2 = false := by
    simp [springHold,bgcPre_other r (i := 0x70E) (by decide) (by decide),h.spring]
  have e : bgcEnter r = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.go).1).1
  cases l : lands cart (bgcPre r) 2 with
  | true => rfl
  | false =>
    have m : probes r 0x1D = bgcPre r 0x1D := by
      unfold probes; rw [h.box]
      change (bif lands cart (bgcPre r) 2 || springHold cart (bgcPre r) 2 then 0 else bgcPre r 0x1D) = _
      rw [l,spring]; rfl
    rw [m] at st
    simp only [bgcPre,e,beq_self_eq_true,Bool.and_true,Bool.cond_true] at st
    generalize r 0x704 = w at st
    generalize r 0x1D = a at st
    revert st; bv_decide

theorem Trigger.of_selected {r : Ram} (go : bgcGo r = true) (page : r 0x6D = 0)
    (box : bgcY (bgcPre r) = 2) (spring : r 0x70E = 0) (hit : Selected (probes r)) : Trigger r :=
  ⟨go,page,box,spring,hit.touch⟩

#print axioms Trigger.landed
#print axioms pipe_event
#print axioms Selected.touch
#print axioms selected_rom_image
#print axioms selected_rom
#print axioms selected_small
end Smb.Model.Game.RoomFire
