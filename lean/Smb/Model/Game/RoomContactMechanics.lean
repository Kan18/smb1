import Smb.Model.Game.RoomFireSide
import Smb.Model.Game.RoomContactCall

/-! Non-trigger lower collisions, both on Mach and in Fns0.full.
Adapted from BonusSideFaith (old Routine/FrameSteps.runTo_more) and
BonusSideStage. Compare the two verified runs at the same first return. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Sim Smb.Sim.Bgc Smb.Model.Play Smb.Movement Smb.Routine.BonusBG
open BonusFoot
open BonusCoinLink (tR bufMapOf projections_agree)
set_option maxRecDepth 12000

/-- Local capabilities at the actual probes. A coin at a foot bypasses
the landing restrictions. A deep foot impede never needs a side condition.
The nonfire premise below handles side pipes. -/
structure Supported (B : Map) (t : T) : Prop where
  foot : footTakes B t = false → NormalFeet B t
  acting : footTakes B t = false → ∀ u, feet B t = some u → ∀ c d, side B u = some (c,d) →
    climbT c = false ∧ c ≠ 0x67 ∧ c ≠ 0x68 ∧ c ≠ 0xFF

private theorem zero_event {r : Ram} {u : T}
    (fs : NormalFeet (bufMapOf r) (t3 (bufMapOf r) (tR r)))
    (fe : feet (bufMapOf r) (t3 (bufMapOf r) (tR r)) = some u) : u.evt = 0 := by
  have z : (t3 (bufMapOf r) (tR r)).evt = 0 := by
    unfold t3 headCheck; dsimp only
    repeat' split
    all_goals unfold BonusCoinLink.cColl BonusCoinLink.c1; split <;> rfl
  unfold feet at fe
  rw [feetV_rom _ _ _ _ fs.miss fs.noAxe fs.noPipe] at fe
  split at fe
  · split at fe
    · cases fe; exact z
    · contradiction
  · cases fe; exact z

/-- Only a pipe trigger can prevent the no-pickup case from being ordinary.
Only the probes reached by this state need tile exclusions. -/
theorem classify_supported {r : Ram} (h : Start r)
    (cap : Supported (bufMapOf r) (t3 (bufMapOf r) (tR r))) {down : Bool}
    (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1) :
    Quiet r ∨ ∃ v, predictAt r = some v := by
  let B := bufMapOf r
  let t := t3 B (tR r)
  cases pk : predictAt r with
  | some v => exact .inr ⟨v,rfl⟩
  | none =>
    left
    change predict B t = none at pk
    unfold predict at pk
    cases miss : footTakes B t with
    | true => rw [miss] at pk; contradiction
    | false =>
      have fs : NormalFeet B t := cap.foot miss
      refine ⟨fs,?_⟩
      intro u fe c d scan
      change feet B t = some u at fe
      change side B u = some (c,d) at scan
      obtain ⟨cl,a,b,f⟩ := cap.acting miss _ fe _ _ scan
      obtain ⟨pos,_,y⟩ := feetV_some fs.miss fs.noAxe fs.noPipe fe
      have high : t.s.y < 207 := by rw [show t.s.y = (tR r).s.y from (t3_height _ _).1]; exact h.high
      have hi := UInt8.lt_of_le_of_lt y high
      have pg : u.pos >>> 16 = 0 := by rw [pos]; exact page_zero h
      refine ⟨?_,?_,cl,a,b,f⟩
      · apply Bool.eq_false_iff.mpr
        intro yes
        simp only [miss,Bool.false_eq_true,ite_false,fs.noAxe,fs.noSpring1,fs.noSpring2,
          fs.noPipe,or_self,fe,pg,ne_eq,not_true_eq_false,UInt8.not_le.mpr hi,scan,yes,ite_true] at pk
        contradiction
      · intro pipe
        apply nf
        rw [ordinary_motion h fs]
        change (Routine.BonusMapKeep.body B false t).evt = 1
        have z := zero_event fs fe
        unfold Routine.BonusMapKeep.body
        unfold feet leftFoot rightFoot at fe
        unfold side at scan
        rw [fe]
        simp only [z,show ((0 : UInt8) == 4) = false by decide,Bool.false_eq_true,ite_false]
        exact RoomFire.selected_event hi scan pipe

private theorem more (B : UInt16) : ∀ (n k : Nat) (s : Plain), ((CPU.runTo B n).run s).2.regs.pc = B →
    ((CPU.runTo B (n+k)).run s).2 = ((CPU.runTo B n).run s).2 := by
  intro n
  induction n with
  | zero => intro k s h; exact Slice.runTo_at B _ _ h
  | succ n ih =>
    intro k s h
    by_cases hs : s.regs.pc = B
    · rw [Slice.runTo_at B _ s hs,Slice.runTo_at B _ s hs]
    · rw [Abs.runTo_succ B n s hs] at h
      rw [show n+1+k = (n+k)+1 by omega, Abs.runTo_succ B (n+k) s hs, Abs.runTo_succ B n s hs]
      exact ih k _ h

/-- Map-independent observation. Either the entire block buffer agrees,
or the first selected foot/side coin is erased and all other cells agree.
No restriction to the 1-1 coin row or to a particular static map. -/
structure Effect (r out : Ram) (down : Bool) : Prop where
  motion : tR out = collideF (bufMapOf r) down (tR r)
  buffer : (Quiet r ∧ bufMapOf out = bufMapOf r) ∨
    ∃ v, predictAt r = some v ∧ Result r v.motion v.cell out

open BonusCoinLink (cellAddr tile_bufMap)

-- Adapted from old Routine/BonusL2Geometry.live_roomTile.
private theorem covers_cells : ∀ n : Fin 416,
    ∃ c : Fin 32, ∃ r : Fin 13, cellAddr c r = (0x500 + n.val).toUInt16 := by native_decide

theorem byte_of_map {a b : Ram} (map : bufMapOf a = bufMapOf b) (i : UInt16)
    (lo : 0x500 ≤ i) (hi : i ≤ 0x69F) : a i = b i := by
  have hlo : 1280 ≤ i.toNat := lo
  have hhi : i.toNat ≤ 1695 := hi
  obtain ⟨c,r,h⟩ := covers_cells ⟨i.toNat - 1280, by omega⟩
  have eq : cellAddr c r = i := by
    rw [h]
    change (1280 + (i.toNat - 1280)).toUInt16 = i
    rw [show 1280 + (i.toNat - 1280) = i.toNat by omega]
    simp
  rw [← eq,←tile_bufMap a _ _ c.isLt r.isLt,←tile_bufMap b _ _ c.isLt r.isLt,map]

theorem Effect.transfer {r a b : Ram} {down : Bool} (e : Effect r a down)
    (motion : tR b = tR a) (map : bufMapOf b = bufMapOf a) : Effect r b down := by
  refine ⟨motion.trans e.motion,?_⟩
  rcases e.buffer with ⟨quiet,h⟩ | ⟨v,pick,mv,clear,keep⟩
  · exact .inl ⟨quiet,map.trans h⟩
  · obtain ⟨_,lo,hi⟩ := selected_coin (selected pick)
    exact .inr ⟨v,pick,motion.trans mv,(byte_of_map map _ lo hi).trans clear,
      fun i l u ne => (byte_of_map map i l u).trans (keep i l u ne)⟩

theorem returned_supported {P : Ram} (image : PrgEq P BonusHead.rom) {r : Ram} (h : Start r)
    (spring : r 0x70E = 0) (speed : r 0x57 ≠ 128)
    (cap : Supported (bufMapOf r) (t3 (bufMapOf r) (tR r)))
    {down : Bool} (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1)
    (a x y p : UInt8) (cyc : UInt64) (irq : (p &&& 4 == 0) = false) :
    let v := BonusHead.run r a x y p cyc 2000 P
    v.regs.pc = 0xB15D ∧ v.bad = false ∧ v.regs.s = 0xF7 ∧ Effect r v.ram down := by
  rcases classify_supported h cap nf with quiet | ⟨v,pick⟩
  · have post := cartridge image r h spring speed quiet down a x y p cyc irq
    let s : Plain := ⟨⟨0xB15A,a,x,y,0xF7,p⟩,r,P,cyc,false⟩
    have eq : BonusHead.run r a x y p cyc 2000 P = BonusHead.run r a x y p cyc 992 P :=
      more 0xB15D 992 1008 s post.1
    dsimp only
    rw [eq]
    obtain ⟨pc,bad,sp,motion,map⟩ := post
    exact ⟨pc,bad,sp,motion,.inl ⟨quiet,map⟩⟩
  · have vel : (t3 (bufMapOf r) (tR r)).s.v ≠ 128 := by rw [t3_speed]; exact speed
    obtain ⟨pc,bad,sp,res⟩ := BonusFoot.cartridge_image image r h spring vel pick a x y p cyc irq
    exact ⟨pc,bad,sp,res.1.trans (predicted_motion h pick down).symm,.inr ⟨v,pick,res⟩⟩

/-- Configurable branch only. Compare both projections to the cartridge.
The player suffix also observes the controller, play predicate and routine. -/
def Fallback (G : Fns0) (r : Ram) : Prop :=
  bgcOk r = false →
    let out := G.bgc r
    let rom := BonusHead.applyHead r 2000
    tR out = tR rom ∧ bufMapOf out = bufMapOf rom ∧ out 0x0A = r 0x0A ∧
      inPlay out = inPlay r ∧ out 0x0E = r 0x0E

private theorem narrow (extra : Nat) (r : Ram) (small : r 0x754 = 1) (ok : bgcOk r = true) :
    AgreeM (BonusHead.applyHead r (1210+extra)) (bgcApply r) := by
  let s : Plain := ⟨⟨0xB15A,0,0,0,0xF7,0x24⟩,r,BonusHead.rom,0,false⟩
  have image : Abs.Code Slice.rom s := by
    intro addr _
    change BonusHead.rom (addr &&& 0x7FFF) = Slice.rom addr
    rw [show BonusHead.rom = cart from Exec.Play.cart_eq]
    unfold cart Slice.rom Abs.romOf
    rw [show (addr &&& 0x7FFF) &&& 0x7FFF = addr &&& 0x7FFF by bv_decide]
  obtain ⟨a,x,y,p,c,R,eq,_,frame⟩ := bgc_plain s image rfl rfl (by change ((0x24 : UInt8) &&& 4 == 0) = false; decide) ok
    (show r 0x754 ≤ 1 by rw [small]; decide)
  have stable := more 0xB15D 1210 extra s (by rw [eq])
  intro i hi
  change ((CPU.runTo 0xB15D (1210+extra)).run s).2.ram i = _
  rw [stable,eq]
  exact frame i (mcell_out hi)

theorem model_observations (G : Fns0) {r : Ram} (small : r 0x754 = 1) (play : inPlay r = true)
    (engine : r 0x0E = 8) (link : Fallback G r) :
    let out := G.full.bgc r
    let rom := BonusHead.applyHead r 2000
    tR out = tR rom ∧ bufMapOf out = bufMapOf rom ∧
    out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  let out := G.full.bgc r
  have e : out = if bgcOk r = true then bgcApply r else G.bgc r := by
    simp only [out,Fns0.full,Exec.Play.bgcOk_eq,Exec.Play.bgcApply_eq]
  dsimp only
  unfold out at e
  rw [e]
  split
  · next ok =>
    obtain ⟨map,motion⟩ := projections_agree (narrow 790 r small ok)
    refine ⟨motion.symm,map.symm,bgcApply_keep _ (by decide),?_,
      (bgcApply_keep _ (by decide)).trans engine⟩
    unfold inPlay
    rw [bgcApply_keep r (i := 0x770) (by decide),bgcApply_keep r (i := 0x772) (by decide)]
    exact play
  · next off =>
    obtain ⟨motion,map,ab,hp,he⟩ := link (Bool.eq_false_iff.mpr off)
    exact ⟨motion,map,ab,hp.trans play,he.trans engine⟩

private theorem effect_apply (r : Ram) (fuel : Nat) (down : Bool)
    (c : Effect r (BonusHead.run r 0 0 0 0x24 0 fuel BonusHead.rom).ram down) :
    Effect r (BonusHead.applyHead r fuel) down := c

theorem model_supported (G : Fns0) {r : Ram} (h : Start r) (spring : r 0x70E = 0)
    (speed : r 0x57 ≠ 128) (cap : Supported (bufMapOf r) (t3 (bufMapOf r) (tR r)))
    (play : inPlay r = true) (link : Fallback G r) {down : Bool}
    (nf : (collideF (bufMapOf r) down (tR r)).evt ≠ 1) :
    let out := G.full.bgc r
    Effect r out down ∧ out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  have post := returned_supported (P := BonusHead.rom) (fun _ => rfl) h spring speed cap nf 0 0 0 0x24 0 (by decide)
  obtain ⟨mv,map,rest⟩ := model_observations G h.small play h.engine link
  exact ⟨(effect_apply r 2000 down post.2.2.2).transfer mv map,rest⟩


/-- The earlier head-coin exit needs no assumptions about the lower probes.
Cells records exact motion and the pointwise block-buffer update. -/
theorem extend_cells {r : Ram} (n extra : Nat)
    (post : BonusHead.Returned r (BonusHead.run r 0 0 0 0x24 0 n)) :
    BonusHead.Cells r (BonusHead.applyHead r (n+extra)) := by
  let s : Plain := ⟨⟨0xB15A,0,0,0,0xF7,0x24⟩,r,BonusHead.rom,0,false⟩
  have eq : BonusHead.run r 0 0 0 0x24 0 (n+extra) = BonusHead.run r 0 0 0 0x24 0 n :=
    more 0xB15D n extra s post.1
  unfold BonusHead.applyHead
  rw [eq]
  exact post.2.2.2

theorem model_head_cells (G : Fns0) {r : Ram} (h : BonusHead.HeadRoom r)
    (play : inPlay r = true) (link : Fallback G r) :
    let out := G.full.bgc r
    BonusHead.Cells r out ∧ out 0x0A = r 0x0A ∧ inPlay out = true ∧ out 0x0E = 8 := by
  obtain ⟨mv,map,rest⟩ := model_observations G h.small play h.engine link
  have cells := extend_cells 760 1240 (BonusHead.cartridge r h 0 0 0 0x24 0 (by decide))
  refine ⟨⟨mv.trans cells.1,?_⟩,rest⟩
  intro i buf
  have bounds := buf
  simp only [Routine.BonusHandleCoin.inBuf,Bool.and_eq_true,decide_eq_true_eq] at bounds
  exact (byte_of_map map i bounds.1 bounds.2).trans (cells.2 i buf)

open Smb.Plan Smb.Hardware

/-- The exact physical observation at the first return. -/
theorem nonfire_supported {δ : Type} [Device δ] (t : Mach δ) {inv r} (st : Stage inv r 0xB15A 0xF7 t.core)
    (h : Start t.p.ram) (spring : t.p.ram 0x70E = 0) (speed : t.p.ram 0x57 ≠ 128)
    (cap : Supported (bufMapOf t.p.ram) (t3 (bufMapOf t.p.ram) (tR t.p.ram)))
    {down : Bool} (nf : (collideF (bufMapOf t.p.ram) down (tR t.p.ram)).evt ≠ 1)
    (k : Nat) (before : ∀ j, j < k → pcAt t j ≠ 0xB15D) (arrived : pcAt t k = 0xB15D) :
    Effect t.p.ram (Mach.run k t).p.ram down := by
  have image : PrgEq t.p.prg BonusHead.rom := prgEq_of_code st.here.code
  have post := returned_supported image h spring speed cap nf t.p.regs.a t.p.regs.x t.p.regs.y t.p.regs.p
    t.p.cyc (beq_eq_false_iff_ne.mpr st.here.i)
  have eq := post_of_call t (F := 2000) (s' := BonusHead.run t.p.ram t.p.regs.a t.p.regs.x
      t.p.regs.y t.p.regs.p t.p.cyc 2000 t.p.prg)
    (by simp only [BonusHead.run,←st.here.pc,←st.here.sp,←st.here.bad]; rfl) post.1 post.2.1 before arrived
  rw [eq]
  exact post.2.2.2

#print axioms classify_supported
#print axioms returned_supported
#print axioms model_supported
#print axioms model_head_cells
#print axioms nonfire_supported
end Smb.Model.Game.RoomContact
