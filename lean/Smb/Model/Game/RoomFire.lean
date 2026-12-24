import Smb.Bound.BonusFaithDPBounds
import Smb.Model.Game.BonusFrameA
import Smb.Model.Game.RoomFireSide

/-! Firing at the unique small-room mouth. The final side action follows old
Routine/BonusL1Side.l1SidePipe_saved. Geometry uses the port of old
Goal/BonusFaithDPBounds, in the reverse direction from event_posF. -/
namespace Smb.Model.Game.RoomFire
open Smb.Movement Smb.Goal.BonusRoom Smb.Goal.BonusFaithDP
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open Smb.Routine.BonusBufSub
open Smb.Routine.BonusBG (collideF coreF)
open Smb.Routine.BonusMapKeep (feetV sides body)
open Smb.Model.Game.BonusCoinLink (c1 cColl)

structure Mouth (p : T) : Prop where
  page : p.yh = 1
  face : p.s.face = 1
  left : 195 ≤ p.pixel
  right : p.pixel ≤ 221
  low : 176 ≤ p.s.y
  high : p.s.y ≤ 180
  speed : p.s.vy < 128 ∨ (p.s.y = 180 ∧ 200 ≤ p.pixel)

private theorem fixed {B : Map} (room : RoomBuf B) {c r : Nat} (hr : r < 13)
    (n : bonusMap.tile c r ≠ 82) (m : coinT (bonusMap.tile c r) = false) :
    B.tile c r = bonusMap.tile c r := by
  obtain ⟨C,b,k⟩ := room
  have e := (k c r hr).resolve_right (fun a => by rw [a.1] at m; contradiction)
  exact ((b c r hr).resolve_right (fun a => n (e.symm.trans a.1))).trans e

theorem rowFacts {B : Map} (room : RoomBuf B) :
    B.tile 12 10 = 0 ∧ B.tile 13 10 = 31 ∧ B.tile 14 10 = 32 ∧
    B.tile 12 11 = 84 ∧ B.tile 13 11 = 84 ∧ B.tile 14 11 = 84 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals exact (fixed room (by decide) (by native_decide) (by native_decide)).trans (by native_decide)

theorem headTile {B : Map} (room : RoomBuf B) {p : T} (l : 195 ≤ p.pixel) (r : p.pixel ≤ 221)
    (lo : 176 ≤ p.s.y) (hi : p.s.y ≤ 180) :
    tileAt B p 8 18 = 0 ∧ p.pixel < 200 ∨
    (tileAt B p 8 18 = 31 ∨ tileAt B p 8 18 = 32) ∧ 200 ≤ p.pixel := by
  obtain ⟨a,b,c,_⟩ := rowFacts room
  have row : rowN p.s.y 18 = 160 := by
    simpa using (by native_decide : ∀ i : Fin 256, 176 ≤ i.val.toUInt8 → i.val.toUInt8 ≤ 180 →
      rowN i.val.toUInt8 18 = 160) ⟨p.s.y.toNat,p.s.y.toNat_lt⟩ (by simpa using lo) (by simpa using hi)
  have eq : tileAt B p 8 18 = B.tile ((p.pixel+8)/16) 10 := by
    change (if rowN p.s.y 18 ≥ 208 then 0 else B.tile ((p.pixel+8)/16) (rowN p.s.y 18 / 16)) = _
    rw [row]; rfl
  rw [eq]
  by_cases x : p.pixel < 200
  · left; rw [show (p.pixel+8)/16 = 12 by omega]; exact ⟨a,x⟩
  right
  refine ⟨?_,by omega⟩
  by_cases g : p.pixel < 216
  · left; rw [show (p.pixel+8)/16 = 13 by omega]; exact b
  · right; rw [show (p.pixel+8)/16 = 14 by omega]; exact c

theorem roomStep {B : Map} (room : RoomBuf B) {x : In} {t : T} (h : Mouth (preT x t)) :
    RoomStep B x t := by
  have head := headTile room h.left h.right h.low h.high
  obtain ⟨C,b,k⟩ := room
  refine ⟨C,b,k,fun ne => ?_⟩
  have e := ((tileAt_bnc b _ _ _).resolve_left ne).2
  rcases head with ⟨a,_⟩|⟨a|a,_⟩ <;> rw [a] at e <;> contradiction

theorem foot {B : Map} (room : RoomBuf B) {p : T} (h : Mouth p) :
    tileAt B p 3 32 = 84 := by
  obtain ⟨_,_,_,a,b,c⟩ := rowFacts room
  have row : rowN p.s.y 32 = 176 := by
    simpa using (by native_decide : ∀ i : Fin 256, 176 ≤ i.val.toUInt8 → i.val.toUInt8 ≤ 180 →
      rowN i.val.toUInt8 32 = 176) ⟨p.s.y.toNat,p.s.y.toNat_lt⟩ (by simpa using h.low) (by simpa using h.high)
  change (if rowN p.s.y 32 ≥ 208 then 0 else B.tile ((p.pixel+3)/16) (rowN p.s.y 32 / 16)) = _
  rw [row]
  have left := h.left
  have right := h.right
  have cols : (p.pixel+3)/16 = 12 ∨ (p.pixel+3)/16 = 13 ∨ (p.pixel+3)/16 = 14 := by omega
  rcases cols with e|e|e <;> rw [e]
  · exact a
  · exact b
  · exact c

theorem mouth_scan {B : Map} (room : RoomBuf B) {u : T} (l : 195 ≤ u.pixel) (r : u.pixel ≤ 221)
    (y : u.s.y = 176) :
    ∃ d, BonusFoot.sideAct u (tileAt B u 2 24) (tileAt B u 13 24) = some (31,d) := by
  obtain ⟨a,b,_⟩ := rowFacts room
  unfold tileAt
  rw [y]
  change ∃ d, BonusFoot.sideAct u (B.tile ((u.pixel+2)/16) 10) (B.tile ((u.pixel+13)/16) 10) = some (31,d)
  by_cases x : u.pixel < 206
  · rw [show (u.pixel+2)/16 = 12 by omega,show (u.pixel+13)/16 = 13 by omega,a,b]
    exact ⟨1,by simp [BonusFoot.sideAct,y]⟩
  · rw [show (u.pixel+2)/16 = 13 by omega,b]
    exact ⟨2,by simp [BonusFoot.sideAct,y]⟩

theorem Mouth.transport {p q : T} (h : Mouth p) (pg : q.yh = p.yh) (f : q.s.face = p.s.face)
    (x : q.pos = p.pos) (y : q.s.y = p.s.y) (v : q.s.vy = p.s.vy) : Mouth q := by
  have px : q.pixel = p.pixel := by simp only [T.pixel,x]
  exact ⟨pg.trans h.page,f.trans h.face,px ▸ h.left,px ▸ h.right,y ▸ h.low,y ▸ h.high,
    by rw [v,y,px]; exact h.speed⟩

private theorem afterHead {B : Map} (room : RoomBuf B) {p : T} (h : Mouth p) :
    (headCheck B p).s.vy < 128 := by
  by_cases hv : p.s.vy < 128
  · unfold headCheck
    simp [UInt8.not_le.mpr hv,hv]
  obtain ⟨y,x⟩ := h.speed.resolve_left hv
  obtain ⟨_,bad⟩|⟨c,_⟩ := headTile room h.left h.right h.low h.high
  · omega
  rcases c with a|a <;> simp [headCheck,y,a,UInt8.not_lt.mp hv,coinT,solidT,tbl5,tgroup]

private theorem landing {B : Map} (room : RoomBuf B) {p : T} (h : Mouth p)
    (hv : p.s.vy < 128) (he : p.evt = 0) (d : Bool) : (body B d p).evt = 1 := by
  have mask : p.s.y &&& 240 = 176 ∧ p.s.y &&& 15 < 5 := by
    have a := h.low
    have b := h.high
    generalize p.s.y = y at a b ⊢
    revert a b; bv_decide
  let u : T := { p with s := { p.s with y := 176, vy := 0, vf := 0, st := 0 } }
  have step : feetV d p (tileAt B p 3 32) (tileAt B p 12 32) = some u := by
    simp [feetV,foot room h,coinT,climbT,tbl5,tgroup,hv,mask.1,mask.2,u]
  unfold body
  rw [step]
  have ne : (u.evt == 4) = false := by change (p.evt == 4) = false; rw [he]; decide
  simp only [ne,Bool.false_eq_true,ite_false]
  obtain ⟨d,scan⟩ := mouth_scan room (u := u) h.left h.right rfl
  exact selected_event (by change (176 : UInt8) < 207; decide) scan ⟨rfl,h.face,Or.inr rfl⟩

private theorem core {B : Map} (room : RoomBuf B) {p : T} (h : Mouth p) (he : p.evt = 0)
    (d : Bool) : (coreF B d p).evt = 1 := by
  have miss : coinT (tileAt B p 8 18) = false := by
    rcases headTile room h.left h.right h.low h.high with ⟨e,_⟩|⟨e|e,_⟩ <;> rw [e] <;> decide
  have vel := afterHead room h
  have hh : Mouth (headCheck B p) ∧ (headCheck B p).evt = 0 := by
    revert vel
    unfold headCheck
    dsimp only
    repeat' split
    all_goals intro vel
    all_goals exact ⟨⟨h.page,h.face,h.left,h.right,h.low,h.high,Or.inl vel⟩,he⟩
  unfold coreF
  simp only [miss,Bool.and_false,Bool.false_eq_true,ite_false,foot room hh.1,
    show coinT 84 = false by decide,show ((84 : UInt8) == 0) = false by decide,Bool.false_and,Bool.or_false]
  exact landing room hh.1 vel hh.2 d

theorem collide {B : Map} (room : RoomBuf B) {p : T} (h : Mouth p) (he : p.evt = 0)
    (d : Bool) : (collideF B d p).evt = 1 := by
  let q := cColl (c1 p)
  have f : Mouth q ∧ q.evt = 0 := by
    unfold q cColl c1
    split <;> exact ⟨h.transport rfl rfl rfl rfl rfl,he⟩
  have hi := UInt8.lt_of_le_of_lt f.1.high (by decide : (180 : UInt8) < 207)
  change (if q.yh != 1 then c1 p else if q.s.y ≥ 207 then q else coreF B d q).evt = _
  simp only [f.1.page,bne_self_eq_false,Bool.false_eq_true,ite_false,UInt8.not_le.mpr hi]
  exact core room f.1 f.2 d

#print axioms collide
#print axioms roomStep
end Smb.Model.Game.RoomFire
