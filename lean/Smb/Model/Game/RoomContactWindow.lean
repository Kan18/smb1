import Smb.Model.Game.RoomContactCall
import Smb.Model.Game.BonusFrameLink

/-! Adapted from old Routine/BonusL2Pickup (zero_live through side_pick).
Use the side-window implication contrapositively when the actual scan is ordinary. -/
namespace Smb.Model.Game.RoomContact
open Smb Smb.Movement Smb.Goal.BonusFaithDP Smb.Goal.BonusRoom Smb.Routine
open BonusBG BonusBufSub BonusMapKeep Smb.Model.Play BonusFoot
open BonusCoinLink (tR bufMapOf cColl c1)
private theorem zero_live {B : Map} (room : RoomBuf B) {c r : Nat} (hr : r < 13)
    (z : bonusMap.tile c r = 0) : B.tile c r = 0 := by
  obtain ⟨m,hb,hc⟩ := room
  have mid : m.tile c r = 0 := by
    rcases hc c r hr with e | ⟨_,e⟩
    · exact e.trans z
    · exact e
  rcases hb c r hr with e | ⟨e,_⟩
  · exact e.trans mid
  · exact False.elim ((by decide : (0 : UInt8) ≠ 0x52) (mid.symm.trans e))

private theorem side_rows : ∀ y : Fin 256, 128 ≤ y.val → y.val ≤ 135 →
    rowNat y.val 18 / 16 = 7 ∧ rowNat y.val 32 / 16 = 8 ∧ rowNat y.val 24 / 16 = 7 := by native_decide

private theorem row_info (y : UInt8) (l : 128 ≤ y) (h : y ≤ 135) :
    BonusBG.rowN y 18 / 16 = 7 ∧ BonusBG.rowN y 32 / 16 = 8 ∧ BonusBG.rowN y 24 / 16 = 7 := by
  exact side_rows ⟨y.toNat,y.toNat_lt⟩ (show 128 ≤ y.toNat from l) (show y.toNat ≤ 135 from h)

private theorem side_feet (t : T) (l r : UInt8) (d : Bool) (low : 128 ≤ t.s.y) (high : t.s.y ≤ 135)
    (ok : 128 ≤ t.s.vy ∨ t.s.y ≤ 132 ∨ l = 0 ∧ r = 0) :
    ∃ u, feetV d t l r = some u ∧ u.pos = t.pos ∧ 128 ≤ u.s.y ∧ u.s.y ≤ 135 := by
  rw [feetV_C]
  unfold feetC
  have round : t.s.y &&& 240 = 128 := by bv_decide
  split
  next ground =>
    split
    · exact ⟨_,rfl,rfl,low,high⟩
    · split
      · split
        · exact ⟨_,rfl,rfl,by simpa only [round] using (UInt8.le_refl 128),by simpa only [round] using (show (128 : UInt8) ≤ 135 by decide)⟩
        · exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ground
          rcases ok with v | y | ⟨rfl,rfl⟩
          · exact (UInt8.not_lt.mpr v) ground.2
          · have nib : t.s.y &&& 15 < 5 := by bv_decide
            contradiction
          · simp [cOf] at ground
      · exact ⟨_,rfl,rfl,low,high⟩
  · exact ⟨_,rfl,rfl,low,high⟩

private theorem side_pick {B : Map} (room : RoomBuf B) (p : T) (d : Bool)
    (head : (p.s.y ≥ 16 && coinT (tileAt B p 8 18)) = false)
    (win : sideWindow p.s.y p.s.vy p.pixel = true) :
    headCheck B p = p ∧ ∃ u, feetV d p (tileAt B p 3 32) (tileAt B p 12 32) = some u ∧
      u.pixel = p.pixel ∧ BonusBG.rowN u.s.y 24 / 16 = 7 ∧ 8 ≤ u.s.y ∧
      ∀ x, tileAt B u x 24 = tileAt B p x 24 := by
  simp only [sideWindow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at win
  obtain ⟨⟨⟨⟨low,high⟩, ok⟩,cl⟩,ch⟩ := win
  obtain ⟨rh,rf,rs⟩ := row_info _ low high
  have headRow : BonusBG.rowN p.s.y 18 < 208 := by omega
  have footRow : BonusBG.rowN p.s.y 32 < 208 := by omega
  have hc : tileAt B p 8 18 = 0 := by
    rw [tileAt_eq, ite_eq_right (by omega), rh]
    rcases room.geom.2 _ 7 cl ch (by decide) (by decide) with z | coin
    · exact z
    · have hy : 16 ≤ p.s.y := by bv_decide
      rw [tileAt_eq, ite_eq_right (by omega), rh, coin] at head
      simp [hy] at head
  constructor
  · simp [headCheck,hc]
  have valid : 128 ≤ p.s.vy ∨ p.s.y ≤ 132 ∨ tileAt B p 3 32 = 0 ∧ tileAt B p 12 32 = 0 := by
    rcases ok with (v | y) | ⟨a,b⟩
    · exact Or.inl v
    · exact Or.inr (.inl y)
    · refine Or.inr (.inr ?_)
      simp only [tileAt_eq, ite_eq_right (by omega : ¬BonusBG.rowN p.s.y 32 ≥ 208), rf]
      exact ⟨zero_live room (by decide) a, zero_live room (by decide) b⟩
  obtain ⟨u, hu, pos, l, h⟩ := side_feet p _ _ d low high valid
  have row := (row_info _ l h).2.2
  have px : u.pixel = p.pixel := congrArg (fun x : UInt32 => (x >>> 8).toNat) pos
  refine ⟨u,hu,px,row,by bv_decide,?_⟩
  intro x
  simp only [tileAt_eq, ite_eq_right (by omega : ¬BonusBG.rowN p.s.y 24 ≥ 208),
    ite_eq_right (by omega : ¬BonusBG.rowN u.s.y 24 ≥ 208), row, rs, px]

theorem no_selection {r : Ram} (h : Start r) (room : RoomBuf (bufMapOf r)) (fs : Quiet r) :
    takeCell (bufMapOf r) (tR r) = none := by
  let B := bufMapOf r
  let p := tR r
  let q := cColl (c1 p)
  have same : q.s.y = p.s.y ∧ q.s.vy = p.s.vy ∧ q.pos = p.pos ∧ q.yh = p.yh := by
    unfold q cColl c1; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  have px : q.pixel = p.pixel := congrArg (fun a : UInt32 => (a >>> 8).toNat) same.2.2.1
  have tiles := tileAt_congr B (t := p) (t' := q) same.2.2.1 same.1
  have sameTake : takeCell B q = takeCell B p := by
    simp only [takeCell,tiles,same.1,same.2.1,same.2.2.2,px]
  have mh : (q.s.y ≥ 16 && coinT (tileAt B q 8 18)) = false := by
    rw [tiles,same.1]; exact old_head_miss h
  have mf : footTakes B (headCheck B q) = false := fs.miss
  obtain ⟨pos,y⟩ := BonusFoot.headCheck_pos B q
  simp only [footTakes,leftFoot,rightFoot,tileAt_congr B pos y,Bool.or_eq_false_iff] at mf
  change takeCell B p = none
  rw [←sameTake]
  unfold takeCell
  split
  · rfl
  simp only [mh,mf.1,mf.2,Bool.false_eq_true,ite_false]
  split
  · next win =>
    obtain ⟨he,u,fe,_,_,low,eq⟩ := side_pick room q false mh win
    have advance : feet B (headCheck B q) = some u := by rw [he]; exact fe
    have scan : ∀ c d, side B u = some (c,d) → coinT c = false :=
      fun c d e => (fs.scan u advance c d e).1
    change ∀ x, tileAt B u x 24 = tileAt B q x 24 at eq
    simp only [side,sideAct,UInt8.not_lt.mpr low,ite_false,eq] at scan
    by_cases l : tileAt B q 2 24 = 0
    · by_cases rr : tileAt B q 13 24 = 0
      · simp [l,rr,coinT]
      · have nc := scan (tileAt B q 13 24) 1 (by simp [l,rr])
        simp [l,nc,show coinT 0 = false by decide]
    · have nc := scan (tileAt B q 2 24) 2 (by simp [l])
      simp [nc,l]
  · rfl

#print axioms no_selection
end Smb.Model.Game.RoomContact
