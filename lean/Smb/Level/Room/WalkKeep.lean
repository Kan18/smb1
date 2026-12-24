import Smb.Model.Game.RoomContact

/-!
# The call of `PlayerBGCollision` in the room: the cells it keeps, through the head and foot checks

A port of `RoomCoverageCaller` and `RoomCoverageFoot`, freed of the game model on which those files rest (their import chain is some
140 modules of title, castle and stream proofs, used only for a list of cells).
-/
namespace Smb.Level.Room.Call
open Smb Smb.Plan Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Model.Game Smb.Movement
open Smb.Routine Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin
open Smb.Routine.BonusCoinPath
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Model.Game.BonusCoinLink (bufMapOf tR projections_agree)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-- Cells that no part of the call writes. -/
def callerCells : List UInt16 :=
  [0x770,0x772,0x75F,0x75C,0x74E,0x0E,0x71F,0x756,0x1B,0x79F,0x6DE,0x71A,0x723,0x746,0x73D,0x70B,0x747,0x704,0x70E,0x716,0x754,0x753,
   0x71B,0x71C,0x71D,0x0A,0xB5,0x7F8,0x7F9,0x7FA,0x26,0x27,0x30,0x31,0x32]

def CallerCopy (r out : Ram) : Prop := ∀ i ∈ callerCells, out i = r i

variable {r s t P : Ram}
theorem CallerCopy.trans (h : CallerCopy r s) (k : CallerCopy s t) : CallerCopy r t :=
  fun i hi => (k i hi).trans (h i hi)

/-- The return address of the call is not among them. -/
theorem caller_push (r : Ram) : CallerCopy r (pushB r) := by
  have ck : callerCells.all (fun i => i != 0x1F7 && i != 0x1F6) = true := by native_decide
  intro i hi
  have k := List.all_eq_true.mp ck i hi
  simp only [Bool.and_eq_true,bne_iff_ne] at k
  simp only [pushB,beq_eq_false_iff_ne.mpr k.1,beq_eq_false_iff_ne.mpr k.2,Bool.cond_false]

theorem caller_coin {u : Plain} (buf : inBuf (erAddr r) = true) (post : HcPost 0xF5 r P u) :
    CallerCopy r u.ram := by
  have ck : callerCells.all (fun i => !inBuf i && !hcW 0xF5 i) = true := by native_decide
  intro i hi
  have k := List.all_eq_true.mp ck i hi
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at k
  exact post.2.2.2 i (fun eq => by have e := k.1; rw [eq,buf] at e; contradiction) k.2

theorem caller_headPart (r P : Ram) : CallerCopy r (headCoinRam 0xF5 r P) := by
  have ck : callerCells.all (fun i => headKeeps i && i != 0x1D && i != 0x490) = true := by native_decide
  intro i hi
  have k := List.all_eq_true.mp ck i hi
  simp only [Bool.and_eq_true,bne_iff_ne] at k
  rw [headCoinRam,headPart_keeps _ _ 4 _ _ (by decide) i k.1.1]
  exact BonusFoot.bgRam_keep r i k.1.2 k.2

theorem caller_probe (h : ∀ i : UInt16, 8 ≤ i → i ≠ 0xFE → (i < 0x100 || 0x200 ≤ i) = true →
    s i = r i) : CallerCopy r s := by
  have ck : callerCells.all (fun i => 8 ≤ i && i != 0xFE && (i < 0x100 || 0x200 ≤ i)) = true := by native_decide
  intro i hi
  obtain ⟨k,d⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ck i hi)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp k
  exact h i (of_decide_eq_true a) (bne_iff_ne.mp b) d

structure CallerPost (P r : Ram) (u : Plain) : Prop where
  frame : Frame 0xF5 P u
  pc : u.regs.pc = 0xBC48
  saved : CallerKept r u.ram
  copy : CallerCopy r u.ram

def CallerBody (P r : Ram) (fuel : Nat) : Prop :=
  ∀ (a x y p : UInt8) (c : UInt64), (p &&& 4 == 0) = false →
    Reach 0xB15D fuel ⟨⟨0xDC64,a,x,y,0xF5,p⟩,r,P,c,false⟩ (CallerPost P r)

open BonusFoot (rom_byte code_image)

private theorem return_coin {P : Ram} (image : PrgEq P BonusHead.rom) {u : Plain} (f : Frame 0xF5 P u) (pc : u.regs.pc = 0xBC48)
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

private theorem from_jsr {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 5 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (fun t => ∃ a' x' y' p' c', t = ⟨⟨0xDC64,a',x',y',0xF5,p'⟩,pushB r,P,c',false⟩ ∧ (p' &&& 4 == 0) = false) := by
  intro m
  obtain ⟨j,a',x',y',p',c',e,h⟩ := jsr_call 0xB15D (fun _ _ eq => by subst_vars; contradiction)
    m a x y p r P cyc false (code_image image (by decide) (codeAt_of_matches _ _ _ (by native_decide))) irq
  exact ⟨j,_,e,a',x',y',p',c',rfl,h⟩

theorem caller_return (image : PrgEq P BonusHead.rom) {fuel : Nat} (body : CallerBody P (pushB r) fuel)
    (a x y p : UInt8) (cycles : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallerCopy r (BonusHead.run r a x y p cycles (5+(fuel+5)) P).ram := by
  have path : Reach 0xB15D (5+(fuel+5)) ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cycles,false⟩
      (fun v => v.regs.pc = 0xB15D ∧ CallerCopy r v.ram) := by
    apply Reach.trans (from_jsr image r a x y p cycles irq)
    rintro _ ⟨aa,xx,yy,pp,cc,rfl,ii⟩
    apply Reach.trans (body aa xx yy pp cc ii)
    intro u post
    have lo : u.ram 0x1F6 = 0x5C := post.saved _ (by decide)
    have hi : u.ram 0x1F7 = 0xB1 := post.saved _ (by decide)
    apply (return_coin image post.frame post.pc lo hi).imp
    rintro v ⟨pc,_,_,eq⟩
    exact ⟨pc,eq.symm ▸ (caller_push r).trans post.copy⟩
  obtain ⟨j,v,e,post⟩ := path 0
  rw [Nat.zero_add,Smb.Slice.runTo_at 0xB15D _ v post.1] at e
  unfold BonusHead.run; rw [e]; exact post.2


open BonusFoot
open Smb.Model.Game.BonusCoinLink (cellAddr_in rowN bufMapOf_congr)
open Smb.Symbolic

def AfterHead (P r : Ram) (t : T) (fuel : Nat) :=
  ∀ u, HeadPost 0xF5 r P t r u → u.ram 0x300 = r 0x300 → u.ram = headCoinRam 0xF5 r P →
    Reach 0xB15D fuel u (CallerPost P r)

variable {P r : Ram}

theorem miss_body (image : PrgEq P BonusHead.rom) (h : Start r) {fuel}
    (tail : AfterHead P r (t3 (bufMapOf r) (tR r)) fuel) : CallerBody P r (180+fuel) := by
  intro aa xx yy pp cc ii
  have headPath := l1HeadNone_ram 0xB15D (fun _ _ eq => by subst_vars; contradiction) 0xF5 r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) h.enabled h.engine h.dry h.small h.crouch h.page h.ypage
    h.high h.area ((headCoin_prg image _ _).trans h.noHeadCoin) ((headHit_prg image _ _).trans h.noBrickHit) aa xx yy pp cc ii
  rw [pre_motion h] at headPath
  apply Reach.trans headPath
  rintro u ⟨hu,h300,ram⟩
  exact tail u hu h300 ram

set_option maxHeartbeats 8000000 in
private theorem foot_saved (stop : UInt16) (hstop : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop) 
    (ram prg : UInt16 → UInt8)
    (hfcode : CodeAt prg 0x5CF6 doFootCheckCode)
    (htcode : CodeAt prg 0x5F8B tileClassCode) (hacode : CodeAt prg 0x63AD adderCode)
    (hbcode : CodeAt prg 0x63B0 blockBufferCode) (hbacode : CodeAt prg 0x1BDD getBlockBufferAddrCode)
    (hawcode : CodeAt prg 0x5D1A awardCode)
    (hhc : CodeAt prg 0x5E05 hcCode) (her : CodeAt prg 0x5E1C erCode) (hrc : CodeAt prg 0x0A4D rcCode)
    (hpb : CodeAt prg 0x0A97 pbCode)
    (hgoc : CodeAt prg 0x3BF8 gocCode) (hout : CodeAt prg 0x0EF4 outCode) (hpro : CodeAt prg 0x0F5F prologueCode)
    (hdig : CodeAt prg 0x0F68 FlagPost.digitCode) (hera : CodeAt prg 0x0F7C eraseCode) (hsp : 0x44 ≤ 0xF5)
    (hpage : ram 0x6D = 0) (hcp : ram 0x753 = 0)
    (t3 : T) (buf : UInt16 → UInt8) (hcf : t3.s.y < 0xCF)
    (hc : (coinT (tileAt (bufMapOf buf) t3 3 0x20) ||
      (tileAt (bufMapOf buf) t3 3 0x20 == 0 && coinT (tileAt (bufMapOf buf) t3 0x0C 0x20))) = true)
    (u : Plain) (hP : HeadPost 0xF5 ram prg t3 buf u) (hv : u.ram 0x300 ≤ 0xE0) :
    Reach stop (200 + (2 + 568)) u (fun v => CallerPost prg u.ram v) := by
  obtain ⟨⟨pc, a, x, y, s, p⟩, r, prg', cyc, bad⟩ := u
  obtain ⟨⟨hb, hpr, hs, hI⟩, hpc, hT, heb, hbuf, hfr⟩ := hP
  dsimp only at hb hpr hs hI hpc hT heb hbuf hfr hv
  subst hb hpc
  subst s prg'
  have hr6D : r 0x6D = 0 := by rw [hfr _ (by decide)]; exact hpage
  have hrcf : r 0xCE < 0xCF := by
    have : (tR r).s.y = r 0xCE := rfl
    rw [← this, hT]; exact hcf
  have hm : bufMapOf r = bufMapOf buf := bufMapOf_congr (fun i h1 h2 => hbuf i h1 h2)
  obtain ⟨hL, hR, hcL, hcR⟩ := foot_tileAt hacode hbcode r hr6D heb hrcf
  rw [hm, hT] at hL hR
  rw [← hL, ← hR] at hc
  have hst : ∀ a : UInt16, headCoinPcs a = true → a ≠ stop := hstop
  have hhere : footCoinHere prg r = true := by
    show (decide (r 0xCE < 0xCF) && (coinT (fL prg r) || (fL prg r == 0 && coinT (fR prg r)))) = true
    simp only [hrcf, decide_true, Bool.true_and]; exact hc
  refine Reach.trans (fun m => footCoin_base_saved (eng := false) stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) m a x y
    0xF5 p r prg cyc hfcode htcode hbcode hbacode hI (by rw [heb]; decide) hhere) ?_
  rintro ⟨⟨pc1, a', x', y', s', p'⟩, ram1, prg', cyc', bad'⟩ ⟨⟨⟨hb, hpr, hs, hI', hpc, h2, h6, h7⟩, hR1⟩, saved1⟩
  dsimp only at hb hpr hs hI' hpc h2 h6 h7 hR1
  subst hb hpc
  subst prg' s'
  refine Reach.trans (fun m => award_base stop (fun a h => hst a (by revert h; unfold headCoinPcs hcPcs gocPcs; bv_decide))
    m _ _ _ 0xF5 p' _ prg _ hawcode hI') ?_
  rintro _ rfl
  have hpx : t3.pixel = (r 0x86).toNat := by rw [← hT]; exact tR_pixel r hr6D
  have hy : t3.s.y = r 0xCE := by rw [← hT]; rfl
  have hcell : bbAddr prg r 0 (footK prg r) = footCell t3 (bufMapOf buf) := by
    unfold footK footCell
    rw [← hL, hpx]; simp only [rowN, hy]
    have e1 : r 0xEB + 1 = 0x0F := by rw [heb]; rfl
    have e2 : r 0xEB + 2 = 0x10 := by rw [heb]; rfl
    show bbAddr prg r 0 (bif coinTile (fL prg r) then r 0xEB + 1 else r 0xEB + 2) = _
    rw [e1, e2, show coinTile (fL prg r) = coinT (fL prg r) from rfl]
    cases coinT (fL prg r)
    · simp only [Bool.cond_false]; rw [← bbAddr_lt, hcR]
    · simp only [Bool.cond_true]; rw [← bbAddr_lt, hcL]
  have hin : inBuf (footCell t3 (bufMapOf buf)) = true := by
    have hr : rowN t3.s.y 0x20 / 16 < 13 := by
      have := row_foot _ hcf; simp only [rowN]; omega
    unfold footCell
    cases coinT (tileAt (bufMapOf buf) t3 3 0x20)
    all_goals
      simp only [Bool.cond_false, Bool.cond_true, inBuf, Bool.and_eq_true, decide_eq_true_eq]
      exact cellAddr_in _ _ hr
  have herA : erAddr ram1 = footCell t3 (bufMapOf buf) := by
    rw [← hcell]; unfold erAddr bbAddr; rw [h2, h6, h7]; rfl
  have hv1 : ram1 0x300 ≤ 0xE0 := by rw [hR1 0x300 (by decide) (by decide) (by decide)]; exact hv
  have hcp1 : ram1 0x753 = 0 := by
    rw [hR1 0x753 (by decide) (by decide) (by decide), hfr _ (by decide)]; exact hcp
  refine (handleCoin stop (fun a h => hst a (by revert h; unfold headCoinPcs; bv_decide)) 0xF5 ram1 prg hhc her hrc
    hpb hgoc hout hpro hdig hera hsp hv1 hcp1 (by rw [herA]; exact hin) _ _ _ p' _ hI').imp ?_
  intro u hu
  have addr : inBuf (erAddr ram1) = true := by rw [herA]; exact hin
  exact ⟨hu.1,hu.2.1,fun i hi => (coin_caller_kept addr hu i hi).trans (saved1 rfl i hi),
    (caller_probe hR1).trans (caller_coin addr hu)⟩

theorem foot_caller (image : PrgEq P BonusHead.rom) (h : Start r) (t : T)
    (hc : footTakes (bufMapOf r) t = true) (high : t.s.y < 207) :
    AfterHead P r t 770 := by
  intro u hu hv eq
  apply (foot_saved 0xB15D (fun _ _ eq => by subst_vars; contradiction) r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (by decide) h.page h.player t r high hc u hu (hv ▸ h.vram)).imp
  intro v post
  refine ⟨post.frame,post.pc,fun i hi => (post.saved i hi).trans (prefix_saved eq i hi),?_⟩
  have prior : CallerCopy r u.ram := by rw [eq]; exact caller_headPart r P
  exact prior.trans post.copy


end Smb.Level.Room.Call
