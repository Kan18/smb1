import Smb.Model.Game.BonusFootReturn

/-! Composition at the real JSR and RTS. The head headPath uses old l1HeadNone_ram,
then the selected branch supplies the foot/side handler and its saved stack. -/
namespace Smb.Model.Game.BonusFoot
set_option maxRecDepth 12000
open Smb Smb.Sim Smb.Sim.Bgc Smb.Routine Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink
open Smb.Model.Game.BonusHead Smb.Model.Game.BonusHead.Rom
open Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin Smb.Routine.BonusHandleCoin

-- HeadCheck's geometric result is independent of the stack used by the JSR.
def t3 (B : Map) (t : T) := headCheck B (cColl (c1 t))
def leftFoot (B : Map) (t : T) := tileAt B t 3 32
def rightFoot (B : Map) (t : T) := tileAt B t 12 32
def footTakes (B : Map) (t : T) : Bool :=
  coinT (leftFoot B t) || leftFoot B t == 0 && coinT (rightFoot B t)

/-- Conditions at the collision entry. All fields are input bytes or the head's current probe. -/
structure Start (r : Ram) : Prop where
  enabled : r 0x716 = 0
  engine : r 0x0E = 8
  dry : r 0x704 = 0
  small : r 0x754 = 1
  crouch : r 0x714 = 0
  page : r 0x6D = 0
  ypage : r 0xB5 = 1
  high : r 0xCE < 207
  area : r 0x74E ≠ 0
  player : r 0x753 = 0
  vram : r 0x300 ≤ 0xE0
  noHeadCoin : headCoin BonusHead.rom (bgRam r) 2 = false
  noBrickHit : headHit BonusHead.rom (bgRam r) 2 = false

theorem pre_motion {r : Ram} (h : Start r) : tR (bgRam r) = cColl (c1 (tR r)) := by
  have st := bgPre_1D r h.enabled h.engine h.dry
  have co := bgPre_490 r h.enabled h.engine
  rw [h.ypage] at co
  unfold cColl c1
  by_cases s : (r 0x1D == 0 || r 0x1D == 3) = true
  all_goals
    simp (disch := decide) only [tR, bgRam_keep r, bgRam_eq r 0x1D, bgRam_eq r 0x490, st, co]
    simp_all

theorem headCheck_pos (m : Map) (t : T) : (headCheck m t).pos = t.pos ∧ (headCheck m t).s.y = t.s.y := by
  unfold headCheck
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem t3_height (B : Map) (t : T) : (t3 B t).s.y = t.s.y ∧ (t3 B t).pos = t.pos := by
  obtain ⟨x,y⟩ := headCheck_pos B (cColl (c1 t))
  unfold t3
  rw [x,y]
  unfold cColl c1; split <;> exact ⟨rfl,rfl⟩

theorem old_head_miss {r : Ram} (h : Start r) :
    ((tR r).s.y ≥ 16 && coinT (tileAt (bufMapOf r) (tR r) 8 18)) = false := by
  have hc := h.noHeadCoin
  have tab : ∀ (base : UInt16) (bytes : List UInt8), codeMatches BonusHead.rom base bytes = true → CodeAt BonusHead.rom base bytes :=
    codeAt_of_matches BonusHead.rom
  rw [headCoin_model (tab _ _ (by native_decide)) (tab _ _ (by native_decide)) (tab _ _ (by native_decide))
    _ (by rw [bgRam_keep r _ (by decide) (by decide)]; exact h.page)
    (by rw [bgRam_keep r _ (by decide) (by decide)]; exact h.small)
    (by rw [bgRam_keep r _ (by decide) (by decide)]; exact h.crouch)
    (by rw [bgRam_keep r _ (by decide) (by decide)]; exact h.high),
    bufMapOf_bgRam, pre_motion h] at hc
  unfold cColl c1 at hc
  split at hc <;> exact hc

structure PickupReturn (P : Ram) (r : Ram) (motion : T) (cell : UInt16) (u : Plain) : Prop where
  frame : Frame 0xF5 P u
  pc : u.regs.pc = 0xBC48
  moved : tR u.ram = motion
  clear : u.ram cell = 0
  others : ∀ i, 0x500 ≤ i → i ≤ 0x69F → i ≠ cell → u.ram i = r i
  saved : CallerKept r u.ram

def Result (r : Ram) (motion : T) (cell : UInt16) (out : Ram) : Prop :=
  tR out = motion ∧ out cell = 0 ∧
    ∀ i, 0x500 ≤ i → i ≤ 0x69F → i ≠ cell → out i = r i

-- The generic call machinery is shared by both pickup branches.
private theorem low_mask (i : UInt16) (lo : i < 0x8000) : i &&& 0x7FFF = i := by
  revert lo; bv_decide

theorem rom_byte {P : Ram} (image : PrgEq P BonusHead.rom) (i : UInt16) (lo : i < 0x8000)
    {b : UInt8} (eq : BonusHead.rom i = b) : P i = b := by
  have hi := image i
  rw [low_mask i lo] at hi
  exact hi.trans eq

theorem code_image {P : Ram} (image : PrgEq P BonusHead.rom) {o : UInt16} {bs : List UInt8}
    (lo : o.toNat + bs.length ≤ 0x8000) (code : CodeAt BonusHead.rom o bs) : CodeAt P o bs := by
  induction bs generalizing o with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨first,rest⟩ := code
    simp only [List.length_cons] at lo
    refine ⟨rom_byte image o (by rw [UInt16.lt_iff_toNat_lt]; simp only [UInt16.reduceToNat]; omega) first,
      ih ?_ rest⟩
    simp only [UInt16.toNat_add, UInt16.reduceToNat]; omega

/-- Instantiate a routine code table from masked cartridge reads. -/
macro "pickup_code" h:term:max : term =>
  `(code_image $h (by decide) (codeAt_of_matches _ _ _ (by native_decide)))

private theorem enter {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    Reach 0xB15D 5 ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (fun u => ∃ a' x' y' p' c', u = ⟨⟨0xDC64,a',x',y',0xF5,p'⟩,pushB r,P,c',false⟩ ∧ (p' &&& 4 == 0) = false) := by
  intro m
  obtain ⟨j,a',x',y',p',c',e,h⟩ := jsr_call 0xB15D (fun _ _ eq => by subst_vars; contradiction)
    m a x y p r P cyc false (pickup_code image) irq
  exact ⟨j,_,e,a',x',y',p',c',rfl,h⟩

private theorem leave {P : Ram} (image : PrgEq P BonusHead.rom) {u : Plain} {r : Ram} {motion cell} (h : PickupReturn P (pushB r) motion cell u) :
    Reach 0xB15D 5 u (fun v => v.regs.pc = 0xB15D ∧ v.bad = false ∧ v.regs.s = 0xF7 ∧ Result r motion cell v.ram) := by
  have lo : u.ram 0x1F6 = 0x5C := h.saved _ (by decide)
  have hi : u.ram 0x1F7 = 0xB1 := h.saved _ (by decide)
  obtain ⟨frame, pc, moved, clear, others, _⟩ := h
  obtain ⟨⟨addr,a,x,y,sp,p⟩,ram,prg,cyc,bad⟩ := u
  obtain ⟨b,prgEq,s,irq⟩ := frame
  dsimp only at b prgEq s irq pc lo hi
  subst bad prg sp addr
  intro m
  obtain ⟨j,a',x',y',p',c',e,_⟩ := rts_coin 0xB15D (fun _ _ e => by subst_vars; contradiction)
    m a x y p ram P cyc false (rom_byte image _ (by decide) (by native_decide)) lo hi irq
  exact ⟨j,_,e,rfl,rfl,rfl,moved,clear,fun i l u ne => (others i l u ne).trans (pushB_other r
    (by revert l u; simp only [bgcOut]; bv_decide))⟩

def CallResult (r : Ram) (motion : T) (cell : UInt16) (v : Plain) : Prop :=
  v.regs.pc = 0xB15D ∧ v.bad = false ∧ v.regs.s = 0xF7 ∧ Result r motion cell v.ram

def Tail (P r : Ram) (t : T) (motion : T) (cell : UInt16) (fuel : Nat) : Prop :=
  ∀ u, HeadPost 0xF5 r P t r u → u.ram 0x300 = r 0x300 → u.ram = headCoinRam 0xF5 r P →
    Reach 0xB15D fuel u (PickupReturn P r motion cell)

private theorem finish_call (P r : Ram) (a x y p : UInt8) (cyc : UInt64) (fuel : Nat)
    {motion cell} (path : Reach 0xB15D fuel ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (CallResult r motion cell)) : CallResult r motion cell (run r a x y p cyc fuel P) := by
  obtain ⟨j,v,e,post⟩ := path 0
  rw [Nat.zero_add,Smb.Slice.runTo_at 0xB15D _ v post.1] at e
  unfold run; rw [e]; exact post

theorem call {P : Ram} (image : PrgEq P BonusHead.rom) (r : Ram) (h : Start (pushB r)) {motion cell fuel}
    (tail : Tail P (pushB r) (t3 (bufMapOf (pushB r)) (tR (pushB r))) motion cell fuel)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    CallResult r motion cell (run r a x y p cyc (5 + (180 + (fuel + 5))) P) := by
  let R := pushB r
  have path : Reach 0xB15D (5 + (180 + (fuel + 5))) ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
      (CallResult r motion cell) := by
    apply Reach.trans (enter image r a x y p cyc irq)
    rintro _ ⟨aa,xx,yy,pp,cc,rfl,ii⟩
    have headPath := l1HeadNone_ram 0xB15D (fun _ _ eq => by subst_vars; contradiction) 0xF5 R P
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) (pickup_code image)
      (pickup_code image) h.enabled h.engine h.dry h.small h.crouch h.page h.ypage
      h.high h.area ((headCoin_prg image _ _).trans h.noHeadCoin) ((headHit_prg image _ _).trans h.noBrickHit) aa xx yy pp cc ii
    rw [pre_motion h] at headPath
    apply Reach.trans headPath
    rintro u ⟨hu,h300,ram⟩
    apply Reach.trans (tail u hu h300 ram)
    exact fun v post => leave image post
  exact finish_call P r a x y p cyc _ path

theorem prefix_saved {P r : Ram} {u : Plain} (eq : u.ram = headCoinRam 0xF5 r P) :
    CallerKept r u.ram := by
  intro i hi
  rw [eq,headCoinRam,head_caller_kept (bgY r) (bgRam r) P i hi]
  apply bgRam_keep <;> revert hi <;> simp only [callerByte] <;> bv_decide

theorem foot_tail {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r) (t : T)
    (hc : footTakes (bufMapOf r) t = true) (high : t.s.y < 207) :
    Tail P r t t (footCell t (bufMapOf r)) 770 := by
  intro u hu hv eq
  apply (l1FootCoin_saved 0xB15D (fun _ _ eq => by subst_vars; contradiction) 0xF5 r P
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (pickup_code image)
    (pickup_code image) (by decide) h.page h.player t r high hc u hu (hv ▸ h.vram)).imp
  rintro v ⟨⟨frame,pc,moved,clear,keep⟩,saved⟩
  exact ⟨frame,pc,moved,clear,keep,fun i hi => (saved rfl i hi).trans (prefix_saved eq i hi)⟩

end Smb.Model.Game.BonusFoot
