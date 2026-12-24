import Smb.Model.Game.BonusSideFaith

namespace Smb.Model.Game.BonusFoot
open Smb Smb.Sim Smb.Model.Play Smb.Movement Smb.Model.Game.BonusCoinLink

private theorem feet_down (d : Bool) (t : T) (l r : UInt8) (noPipe : ¬ (l = 16 ∧ r = 17)) :
    feetV d t l r = feetV false t l r := by
  have b : (d && r == 17 && l == 16) = false := by
    apply Bool.eq_false_iff.mpr; intro yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes; exact noPipe ⟨yes.2,yes.1.2⟩
  simp only [feetV,b,Bool.false_and,Bool.false_eq_true,ite_false]

private theorem side_keeps {B t x} (hi : t.s.y < 207) (pick : PairPick B t 2 13 24 x) :
    sides t (tileAt B t 2 24) (tileAt B t 13 24) = t := by
  rw [sides_small _ _ _ hi]
  cases pick with
  | left c =>
    have cc : tileAt B t 2 24 = 194 ∨ tileAt B t 2 24 = 195 := by simpa [coinT] using c
    rcases cc with eq|eq <;> by_cases low : t.s.y < 8 <;> simp [sideAct,low,eq,sideHit_C2,sideHit_C3]
  | right z c =>
    have cc : tileAt B t 13 24 = 194 ∨ tileAt B t 13 24 = 195 := by simpa [coinT] using c
    rcases cc with eq|eq <;> by_cases low : t.s.y < 8 <;> simp [sideAct,low,z,eq,sideHit_C2,sideHit_C3]

theorem predicted_motion {r v} (h : Start r) (pick : predictAt r = some v) (down : Bool) :
    Routine.BonusBG.collideF (bufMapOf r) down (tR r) = v.motion := by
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
  change (if footTakes B t then t else Routine.BonusMapKeep.body B down t) = v.motion
  have sel : Selected B t v := selected pick
  cases sel with
  | foot pair =>
    have yes : footTakes B t = true := by
      cases pair with
      | left h => simp [footTakes,leftFoot,h]
      | right z c => simp [footTakes,leftFoot,rightFoot,z,c]
    simp [yes]
  | side no np adv pair =>
    rename_i u x
    rw [if_neg (Bool.eq_false_iff.mp no)]
    change (match feetV down t (leftFoot B t) (rightFoot B t) with
      | none => impede t t.s.move
      | some w => if w.evt == 4 then w else sides w (tileAt B w 2 24) (tileAt B w 13 24)) = u
    rw [feet_down down _ _ _ np]
    unfold feet at adv
    rw [adv]
    have high : t.s.y < 207 := by rw [(t3_height B p).1]; exact h.high
    have uy : u.s.y < 207 := by
      rcases (landing_geometry adv).2 with e|e
      · rw [e]; exact high
      · rw [e]; have le : t.s.y &&& 240 ≤ t.s.y := by generalize t.s.y = y; bv_decide
        exact UInt8.lt_of_le_of_lt le high
    simp [side_keeps uy pair]

/-- Direct leaf for the original masked certificate, for either value of Down. -/
theorem pickup_successor (G : Fns0) {a r v} (agree : AgreeM a r) (h : Start a)
    (spring : a 0x70E = 0) (speed : a 0x57 ≠ 128) (pick : predictAt a = some v) (down : Bool) :
    let out := (withPickups G).full.bgc r
    tR out = Routine.BonusBG.collideF (bufMapOf r) down (tR r) ∧ out v.cell = 0 ∧
      Goal.BonusFaithDP.CoinMono (bufMapOf out) (bufMapOf r) ∧
      Goal.BonusFaithDP.CoinGone (bufMapOf r) (tR r) (bufMapOf out) := by
  obtain ⟨mv,z,_,obs⟩ := model_outcome G agree h spring speed pick
  obtain ⟨m,t⟩ := projections_agree agree
  refine ⟨mv.trans ?_,z,obs⟩
  rw [←m,←t]
  exact (predicted_motion h pick down).symm

/-- The lower-probe wrapper preserves the prior head case even when one or
both feet also see a coin. -/
theorem head_priority (G : Fns0) {a r : Ram} (agree : AgreeM a r) (h : BonusHead.HeadRoom a) :
    (withPickups G).full.bgc r = G.full.bgc r := by
  let b := BonusHead.modelInput r
  have ba : AgreeM b a := fun i hi => (BonusHead.input_agree r i hi).trans (agree i hi).symm
  have H : BonusHead.HeadRoom b := BonusHead.room_agree ba h (by change (0 : UInt8) ≤ 0xE0; decide)
  have coin := BonusHead.hit b H
  rw [BonusHead.size H,Bgc.bgRam_eq] at coin
  change Exec.Routine.headCoin Exec.Play.cart (Exec.Play.bgcPre b) 2 = true at coin
  have miss : pickupTest b = false := by simp [pickupTest,coin]
  simp only [Fns0.full,withPickups,show pickupTest (BonusHead.modelInput r) = false from miss,
    Bool.false_eq_true,ite_false]

#print axioms head_priority
#print axioms pickup_successor
end Smb.Model.Game.BonusFoot
