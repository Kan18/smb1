import Smb.Model.Game.BonusSideLink

namespace Smb.Model.Game.BonusFoot
open Smb Smb.Model.Play Smb.Sim Smb.Movement Smb.Model.Game.BonusCoinLink Smb.Model.Game.BonusHead

def probeAddr (t : T) (x y : Nat) := cellAddr ((t.pixel + x) / 16) (rowN t.s.y y / 16)

inductive PairPick (B : Map) (t : T) (l r y : Nat) : Nat → Prop
  | left (coin : coinT (tileAt B t l y) = true) : PairPick B t l r y l
  | right (empty : tileAt B t l y = 0) (coin : coinT (tileAt B t r y) = true) : PairPick B t l r y r

inductive Selected (B : Map) (t : T) : Pickup → Prop
  | foot {x} (pair : PairPick B t 3 12 32 x) : Selected B t ⟨t,probeAddr t x 32⟩
  | side {u x} (miss : footTakes B t = false) (noPipe : ¬ (leftFoot B t = 16 ∧ rightFoot B t = 17)) (advance : feet B t = some u)
      (pair : PairPick B u 2 13 24 x) : Selected B t ⟨u,probeAddr u x 24⟩

theorem selected {B t v} (pk : predict B t = some v) : Selected B t v := by
  unfold predict at pk
  split at pk
  · next yes =>
      cases pk
      unfold footCell
      cases l : coinT (tileAt B t 3 32) with
      | true => exact .foot (.left l)
      | false =>
        have both : tileAt B t 3 32 = 0 ∧ coinT (tileAt B t 12 32) = true := by
          simpa [footTakes,leftFoot,rightFoot,l] using yes
        exact .foot (.right both.1 both.2)
  · next no =>
      dsimp only at pk
      split at pk
      · contradiction
      · next ordinary =>
        have noPipe : ¬ (leftFoot B t = 16 ∧ rightFoot B t = 17) := fun h => ordinary (.inr (.inr (.inr h)))
        split at pk
        · contradiction
        · next u fe =>
            split at pk
            · contradiction
            · split at pk
              · contradiction
              · next c d act =>
                  split at pk
                  · next coin =>
                      cases pk
                      unfold side sideAct at act
                      split at act
                      · contradiction
                      · split at act
                        · next left =>
                            cases act
                            simpa [sideCell,left,probeAddr] using
                              (Selected.side (Bool.eq_false_iff.mpr no) noPipe fe (PairPick.left coin))
                        · next left =>
                            split at act
                            · cases act
                              have zero := Classical.not_not.mp left
                              simpa [sideCell,zero,probeAddr] using
                                (Selected.side (Bool.eq_false_iff.mpr no) noPipe fe (PairPick.right zero coin))
                            · contradiction
                  · contradiction

private theorem outside (r : Ram) (c row : Nat) (hc : 32 ≤ c) : (bufMapOf r).tile c row = 0 := by
  unfold Map.tile; simp only [bufMapOf,Nat.not_lt_zero,ite_false,Nat.sub_zero]
  apply getElem!_neg; simp; omega

theorem probe_coin {r t x y} (hc : coinT (tileAt (bufMapOf r) t x y) = true) :
    coinT (r (probeAddr t x y)) = true ∧ 0x500 ≤ probeAddr t x y ∧ probeAddr t x y ≤ 0x69F := by
  change coinT (if rowN t.s.y y ≥ 208 then 0 else (bufMapOf r).tile ((t.pixel+x)/16) (rowN t.s.y y / 16)) = true at hc
  split at hc
  · contradiction
  · next hr =>
    by_cases col : (t.pixel+x)/16 < 32
    · rw [tile_bufMap _ _ _ col (by omega)] at hc
      exact ⟨hc,cellAddr_in _ _ (by omega)⟩
    · rw [outside _ _ _ (by omega)] at hc; contradiction

theorem selected_coin {r t v} (sel : Selected (bufMapOf r) t v) :
    coinT (r v.cell) = true ∧ 0x500 ≤ v.cell ∧ v.cell ≤ 0x69F := by
  cases sel with
  | foot p => cases p <;> apply probe_coin <;> assumption
  | side _ _ _ p => cases p <;> apply probe_coin <;> assumption

-- Landing rounds Y down by at most four at these heights. The side probe stays in row 7.
theorem landing_geometry {B t u} (fe : feet B t = some u) :
    u.pos = t.pos ∧ (u.s.y = t.s.y ∨ u.s.y = t.s.y &&& 0xF0) := by
  unfold feet feetV at fe
  dsimp only at fe
  repeat' split at fe
  all_goals first | contradiction | cases fe; exact ⟨rfl,Or.inl rfl⟩ | cases fe; exact ⟨rfl,Or.inr rfl⟩

private theorem side_row : ∀ y : Fin 256, 128 ≤ y.val → y.val ≤ 135 →
    rowN y.val.toUInt8 24 = 112 ∧ rowN (y.val.toUInt8 &&& 0xf0) 24 = 112 := by native_decide

private theorem geometry {B p t} (fe : feet B (t3 B p) = some t)
    (win : sideWindow p.s.y p.s.vy p.pixel = true) :
    t.pixel = p.pixel ∧ rowN t.s.y 24 = 112 ∧
    ∀ x, tileAt B t x 24 = tileAt B p x 24 := by
  simp only [sideWindow,Bool.and_eq_true,decide_eq_true_eq] at win
  obtain ⟨⟨⟨⟨lo,hi⟩,_⟩,_⟩,_⟩ := win
  have rows := side_row ⟨_,UInt8.toNat_lt p.s.y⟩ (UInt8.le_iff_toNat_le.mp lo) (UInt8.le_iff_toNat_le.mp hi)
  simp only [UInt8.ofNat_toNat] at rows
  obtain ⟨xp,yp⟩ := landing_geometry fe
  obtain ⟨yy,xx⟩ := t3_height B p
  rw [yy] at yp
  have px : t.pixel = p.pixel := congrArg (fun a : UInt32 => (a >>> 8).toNat) (xp.trans xx)
  have row : rowN t.s.y 24 = 112 := by rcases yp with y|y <;> rw [y] <;> first | exact rows.1 | exact rows.2
  refine ⟨px,row,fun x => ?_⟩
  change (if rowN t.s.y 24 ≥ 208 then 0 else B.tile ((t.pixel+x)/16) (rowN t.s.y 24 / 16)) = _
  change _ = (if rowN p.s.y 24 ≥ 208 then 0 else B.tile ((p.pixel+x)/16) (rowN p.s.y 24 / 16))
  rw [px,row,rows.1]

private theorem t3_tiles (B : Map) (p : T) (x y : Nat) : tileAt B (t3 B p) x y = tileAt B p x y := by
  simp only [tileAt,T.pixel,(t3_height B p).1,(t3_height B p).2]

theorem named_cell {r v} (h : Start r) (pick : predictAt r = some v) {c}
    (take : takeCell (bufMapOf r) (tR r) = some (c,7)) : v.cell = cellAddr c 7 := by
  let B := bufMapOf r
  let p := tR r
  change takeCell B p = some (c,7) at take
  have yy : p.yh = 1 := h.ypage
  have hi : ¬ p.s.y ≥ 207 := UInt8.not_le.mpr h.high
  have miss : (p.s.y ≥ 16 && coinT (tileAt B p 8 18)) = false := old_head_miss h
  simp only [takeCell, yy, bne_self_eq_false, hi, decide_false, Bool.or_self, Bool.false_eq_true,
    ite_false, miss] at take
  have px : (t3 B p).pixel = p.pixel := congrArg (fun a : UInt32 => (a >>> 8).toNat) (t3_height B p).2
  have sel : Selected B (t3 B p) v := selected pick
  cases sel with
  | foot pair =>
    cases pair with
    | left l =>
      rw [t3_tiles] at l
      simp [l] at take
      simp [probeAddr,px,(t3_height B p).1,take.1,take.2]
    | right l f =>
      rw [t3_tiles] at l f
      simp only [l,show coinT 0 = false by decide,f,beq_self_eq_true,Bool.true_and,Bool.false_eq_true,ite_false,ite_true, Option.some.injEq,Prod.mk.injEq] at take
      simp [probeAddr,px,(t3_height B p).1,take.1,take.2]
  | side no _ fe pair =>
    simp only [footTakes,leftFoot,rightFoot,t3_tiles,Bool.or_eq_false_iff] at no
    simp only [no.1,no.2,Bool.false_eq_true,ite_false] at take
    split at take
    · next win =>
      obtain ⟨sx,row,tiles⟩ := geometry fe win
      cases pair with
      | left coin =>
        rw [tiles] at coin
        simp [coin] at take
        simp [probeAddr,sx,row,take]
      | right l coin =>
        rw [tiles] at l coin
        simp only [l,show coinT 0 = false by decide,coin,beq_self_eq_true,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,Option.some.injEq,Prod.mk.injEq, and_true] at take
        simp [probeAddr,sx,row,take]
    · contradiction

theorem coin_posts {r v out} (h : Start r) (pick : predictAt r = some v)
    (obs : Result r v.motion v.cell out) :
    CoinMono (bufMapOf out) (bufMapOf r) ∧ CoinGone (bufMapOf r) (tR r) (bufMapOf out) := by
  constructor
  · intro c
    by_cases col : c < 32
    · rw [tile_bufMap _ _ _ col (by decide),tile_bufMap _ _ _ col (by decide)]
      by_cases eq : cellAddr c 7 = v.cell
      · rw [eq, obs.2.1]; intro bad; contradiction
      · obtain ⟨lo,hi⟩ := cellAddr_in c 7 (by decide)
        rw [obs.2.2 _ lo hi eq]; exact id
    · rw [outside _ _ _ (by omega),outside _ _ _ (by omega)]; exact id
  · intro c take
    by_cases col : c < 32
    · rw [tile_bufMap _ _ _ col (by decide),← named_cell h pick take,obs.2.1]; decide
    · rw [outside _ _ _ (by omega)]; decide

end Smb.Model.Game.BonusFoot
