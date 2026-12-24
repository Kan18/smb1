import Smb.Level.Surface.PoleCollides

/-!
# The collision beside the flagpole's shaft

`collides_above`: `collides` at heights above `$A0`, with the map `Shaft`: in rows 0 to 9 of columns 196 to 199 there is nothing but the pole.
Up to pixel 3186 he reads no other column; column 200 is left out, as its cells are also those of column 168, which has a block in row 7. His feet find nothing
to stand on and his sides no wall; only his head can end a rise.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play
open Smb.Bound.Opening33 (X stopped readX)
set_option maxRecDepth 12000

def shaft (a : UInt16) : Bool := a &&& 0xFF00 == 0x500 && a &&& 0xFF < 0xA0 && 4 ≤ a &&& 0xF && a &&& 0xF ≤ 7
def Bare (t : UInt8) : Prop := t = 0 ∨ t = 0x24 ∨ t = 0x25
def Shaft (r : Ram) : Prop := ∀ a, shaft a = true → Bare (r a)

structure Above (r : Ram) : Prop where
  map : Shaft r
  page : r 0x6D = 0x0C
  x1 : 0x40 ≤ r 0x86
  x3 : r 0x86 < 0x73
  y : r 0xCE < 0xA0
  spring : r 0x70E = 0
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  screen : r 0xB5 = 1
  live : r 0x716 = 0
  engine : r 0x0E = 8

/-- As the theorems of the pole's foot ask for it. -/
theorem Above.x2 {r : Ram} (h : Above r) : r 0x86 < 0x80 := UInt8.lt_trans h.x3 (by decide)

theorem shaft_out (a : UInt16) (ha : shaft a = true) : bgcW.contains a = false ∧ (a == 0xEB) = false ∧ a ≠ 0x1D ∧ a ≠ 0x490 := by
  revert ha; unfold shaft; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
theorem in_W : bgcW.contains 0x1D = true ∧ bgcW.contains 0x9F = true := by decide
theorem cell_shaft (x y dx dy : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x73) (y1 : y < 0xA0) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) (lo : 0x20 ≤ y + dy) :
    shaft (cellAt x y dx dy) = true := by
  unfold shaft cellAt; bv_decide

theorem tile_cell {q : Ram} (p : q 0x6D = 0x0C) (k : UInt8) : bbTile cart q 0 k = q (cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k)) := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  have e : cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) = bbAddr cart q 0 k &&& 0x7FF := by
    rw [← ex, ← ey]; unfold cellAt; rw [← p, ← ep]; rfl
  rw [e]; rfl

theorem bare_tile {q : Ram} (b : Shaft q) (p : q 0x6D = 0x0C) (x1 : 0x40 ≤ q 0x86) (x2 : q 0x86 < 0x73) (y : q 0xCE < 0xA0) {k dx dy : UInt8}
    (e : bbXAdd cart k = dx ∧ bbYAdd cart k = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) (lo : 0x20 ≤ q 0xCE + dy) : Bare (bbTile cart q 0 k) := by
  rw [tile_cell p, e.1, e.2]; exact b _ (cell_shaft _ _ _ _ x1 x2 y hx hy lo)

theorem bare_climb {t : UInt8} (h : Bare t) : t = 0 ∨ climbable t = true := by
  rcases h with rfl | rfl | rfl <;> decide
theorem bare_up {t : UInt8} (h : Bare t) : upperHit t = false := by rcases h with rfl | rfl | rfl <;> decide

theorem extent : cart ((0xDC62 + (0 : UInt8).toUInt16) &&& 0x7FFF) = 0x20 ∧ cart ((0xDC62 + (1 : UInt8).toUInt16) &&& 0x7FFF) = 0x10 := by native_decide

theorem high_add (y : UInt8) (h : y < 0xA0) : 0x20 ≤ y + 0x20 ∧ (8 ≤ y → 0x20 ≤ y + 0x18) ∧ (0x20 ≤ y → 0x20 ≤ y + 4 ∧ 0x20 ≤ y + 8) ∧ (0x10 ≤ y → 0x20 ≤ y + 0x12) ∧
    y < 0xCF ∧ ¬ 0xE4 ≤ y ∧ ¬ 0xD0 ≤ y ∧ (0x20 ≤ y → 8 ≤ y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- What holds of the state his head and feet are checked with. -/
structure Air (q : Ram) (yb : UInt8) : Prop where
  map : Shaft q
  page : q 0x6D = 0x0C
  x1 : 0x40 ≤ q 0x86
  x2 : q 0x86 < 0x73
  y : q 0xCE < 0xA0
  spring : q 0x70E = 0
  size : q 0x754 ≤ 1
  crouch : q 0x714 = 0 ∨ q 0x754 = 0
  box : yb = bif q 0x714 != 0 || q 0x754 != 0 then 2 else 0

theorem Air.box2 {q : Ram} {yb : UInt8} (a : Air q yb) : yb = 0 ∨ yb = 2 := by
  rw [a.box]; cases (q 0x714 != 0 || q 0x754 != 0) <;> simp

theorem index_one (u w : UInt8) (s : u ≤ 1) (c : w = 0 ∨ u = 0) (z : (w != 0 || u != 0) = true) : u + (bif w == 0 then 0 else 1) = 1 := by
  simp only [bne] at z; bv_decide
theorem index_zero (u w : UInt8) (z : (w != 0 || u != 0) = false) : u + (bif w == 0 then 0 else 1) = 0 := by
  simp only [bne] at z; bv_decide

theorem Air.headTile {q : Ram} {yb : UInt8} (a : Air q yb) (p : headProbed cart q = true) : Bare (headTile cart q yb) := by
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem a.box2))
  have hi := high_add _ a.y
  refine bare_tile a.map a.page a.x1 a.x2 a.y ad.1 (by decide) (box_small yb a.box2).1 ?_
  have p := of_decide_eq_true p
  obtain ⟨e0, e1⟩ := extent
  by_cases z : (q 0x714 != 0 || q 0x754 != 0) = true
  · have i := index_one _ _ a.size a.crouch z
    rw [i, e1] at p
    have : yb = 2 := by rw [a.box, z]; rfl
    subst this; exact hi.2.2.2.1 p
  · have z : (q 0x714 != 0 || q 0x754 != 0) = false := by simpa using z
    have i := index_zero _ _ z
    rw [i, e0] at p
    have : yb = 0 := by rw [a.box, z]; rfl
    subst this; exact (hi.2.2.1 p).1

theorem Air.feet {q : Ram} {yb : UInt8} (a : Air q yb) : Bare (footTileL cart q yb) ∧ Bare (footTileR cart q yb) := by
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem a.box2))
  have hi := high_add _ a.y
  exact ⟨bare_tile a.map a.page a.x1 a.x2 a.y ad.2.1 (by decide) (by decide) hi.1, bare_tile a.map a.page a.x1 a.x2 a.y ad.2.2.1 (by decide) (by decide) hi.1⟩

theorem Air.foot {q : Ram} {yb : UInt8} (a : Air q yb) : Bare (footTile cart q yb) := by
  unfold footTile; cases footTileL cart q yb == 0
  · exact a.feet.1
  · exact a.feet.2

theorem Air.none {q : Ram} {yb : UInt8} (a : Air q yb) : footSolid cart q yb = false := by
  unfold footSolid footProbed
  rcases bare_climb a.foot with t | t <;> simp [t]

/-- What holds of the state his sides are checked in. -/
structure Beside (s : Ram) (yb : UInt8) : Prop where
  map : Shaft s
  page : s 0x6D = 0x0C
  x1 : 0x40 ≤ s 0x86
  x2 : s 0x86 < 0x73
  y : s 0xCE < 0xA0
  eb : s 0xEB = bbOffset cart yb
  box : yb = 0 ∨ yb = 2

theorem Beside.tiles {s : Ram} {yb : UInt8} (a : Beside s yb) : (0x20 ≤ s 0xCE → Bare (sideTile cart s 3) ∧ Bare (sideTile cart s 5)) ∧
    (8 ≤ s 0xCE → Bare (sideTile cart s 4) ∧ Bare (sideTile cart s 6)) := by
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem a.box))
  have hi := high_add _ a.y
  have d := box_small yb a.box
  have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart yb + k) = dx ∧ bbYAdd cart (bbOffset cart yb + k) = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20)
      (lo : 0x20 ≤ s 0xCE + dy) : Bare (sideTile cart s k) := by
    unfold sideTile; rw [a.eb]; exact bare_tile a.map a.page a.x1 a.x2 a.y e hx hy lo
  refine ⟨fun h => ?_, fun h => ⟨rd ad.2.2.2.2.1 (by decide) (by decide) (hi.2.1 h), rd ad.2.2.2.2.2.2 (by decide) (by decide) (hi.2.1 h)⟩⟩
  have lo : 0x20 ≤ s 0xCE + sideDy yb := by
    rcases d.2.2.2 with k | k <;> rw [k.2]
    · exact (hi.2.2.1 h).2
    · exact hi.2.1 (hi.2.2.2.2.2.2.2 h)
  exact ⟨rd ad.2.2.2.1 (by decide) d.2.1 lo, rd ad.2.2.2.2.2.1 (by decide) d.2.1 lo⟩

/-- His sides find the pole or nothing. -/
theorem Beside.finds {s : Ram} {yb : UInt8} (a : Beside s yb) : sideHitProbe cart s = 0 ∨ climbable (sideTile cart s (sideHitProbe cart s)) = true := by
  have t := a.tiles
  have hi := high_add _ a.y
  have u3 : (decide (0x20 ≤ s 0xCE) && upperHit (sideTile cart s 3)) = false := by
    by_cases h : 0x20 ≤ s 0xCE
    · rw [bare_up (t.1 h).1, Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  have u5 : (decide (0x20 ≤ s 0xCE) && upperHit (sideTile cart s 5)) = false := by
    by_cases h : 0x20 ≤ s 0xCE
    · rw [bare_up (t.1 h).2, Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  have e : sideHitProbe cart s = bif decide (s 0xCE < 8) then 0 else bif sideTile cart s 4 != 0 then 4 else bif sideTile cart s 6 != 0 then 6 else 0 := by
    unfold sideHitProbe
    simp only [u3, u5, decide_eq_false hi.2.2.2.2.2.1, decide_eq_false hi.2.2.2.2.2.2.1, Bool.cond_false, Bool.or_false]
  by_cases h : s 0xCE < 8
  · left; rw [e, decide_eq_true h]; rfl
  · rw [decide_eq_false h, Bool.cond_false] at e
    have k := t.2 (by revert h; generalize s 0xCE = v; bv_decide)
    cases z4 : sideTile cart s 4 != 0
    · cases z6 : sideTile cart s 6 != 0
      · left; rw [e, z4, z6]; rfl
      · rw [z4, z6] at e
        right; rw [show sideHitProbe cart s = 6 from e]
        exact (bare_climb k.2).resolve_left (by simpa using z6)
    · rw [z4] at e
      right; rw [show sideHitProbe cart s = 4 from e]
      exact (bare_climb k.1).resolve_left (by simpa using z4)

/-! ## The state behind it -/

theorem Above.air {r : Ram} (h : Above r) : bgcEnter r = true ∧ bgcGo r = true ∧ Air (bgcPre r) (bgcY (bgcPre r)) := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [h.live, h.engine]; decide
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  refine ⟨en, by unfold bgcGo; rw [en, h.screen, decide_eq_true (high_add _ h.y).2.2.2.2.1]; rfl, ?_⟩
  refine ⟨fun a ha => by rw [o (shaft_out a ha).2.2.1 (shaft_out a ha).2.2.2]; exact h.map a ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o (by decide) (by decide)]; exact h.page
  · rw [o (by decide) (by decide)]; exact h.x1
  · rw [o (by decide) (by decide)]; exact h.x3
  · rw [o (by decide) (by decide)]; exact h.y
  · rw [o (by decide) (by decide)]; exact h.spring
  · rw [o (by decide) (by decide)]; exact h.size
  · rw [o (by decide) (by decide), o (by decide) (by decide)]; exact h.crouch
  · unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), h.dry]; rfl

theorem Air.quiet {q : Ram} {yb : UInt8} (a : Air q yb) : lands cart q yb = false ∧ impeded cart q yb = false := by
  unfold lands impeded; rw [a.none]; exact ⟨rfl, rfl⟩

/-- He does not land and is not stopped: the feet leave every cell but `$9F` alone. -/
theorem Air.springless {q : Ram} {yb : UInt8} (a : Air q yb) : springHold cart q yb = false := by
  unfold springHold; rw [a.spring]; exact Bool.and_false _
theorem Air.keeps {q : Ram} {yb : UInt8} (a : Air q yb) {i : UInt16} (n : i ≠ 0x9F) : footApply q yb i = q i := by
  by_cases w : bgcW.contains i = true
  · have c : i = 0x1D ∨ i = 0x490 ∨ i = 0xCE ∨ i = 0x9F ∨ i = 0x433 ∨ i = 0x484 ∨ i = 0x57 ∨ i = 0x785 ∨ i = 0x86 ∨ i = 0x6D := by
      simpa only [bgcW, List.contains_cons, List.contains_nil, Bool.or_eq_true, beq_iff_eq, Bool.false_eq_true, or_false] using w
    have l := a.quiet.1
    have m := a.quiet.2
    have h := a.springless
    rcases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inl => exact absurd rfl n
    all_goals unfold footApply; simp [l, m, h]
  · exact footApply_other _ _ (by simpa using w)
theorem Air.keeps9 {q : Ram} {yb : UInt8} (a : Air q yb) : footApply q yb 0x9F = headSpeed cart q yb := by
  unfold footApply; simp [a.quiet.1]

theorem Above.beside {r : Ram} (h : Above r) : Beside (sideInput r) (bgcY (bgcPre r)) := by
  have a := h.air.2.2
  have k {i : UInt16} (e : (i == 0xEB) = false) (n : i ≠ 0x9F) : sideInput r i = bgcPre r i := (side_eq _ _ _ e).trans (a.keeps n)
  refine ⟨fun c hc => ?_, by rw [k (by decide) (by decide)]; exact a.page, by rw [k (by decide) (by decide)]; exact a.x1, by rw [k (by decide) (by decide)]; exact a.x2,
    by rw [k (by decide) (by decide)]; exact a.y, sideRam_EB _ _, a.box2⟩
  rw [k (shaft_out c hc).2.1 (fun e => absurd (shaft_out c hc).1 (by rw [e, in_W.2]; decide))]; exact a.map c hc

theorem climb_shows {t : UInt8} (h : climbable t = true) : hiddenBlock t = false := by
  revert h; unfold climbable climbExt hiddenBlock; bv_decide

theorem Above.behind {r : Ram} (h : Above r) {i : UInt16} (hi : i ≠ 0x490) : collided r i = footApply (bgcPre r) (bgcY (bgcPre r)) i := by
  obtain ⟨en, go, a⟩ := h.air
  by_cases w : bgcW.contains i = true
  · have f := h.beside.finds
    have wall : wallOf (sideInput r) = 0 := by
      unfold wallOf
      rcases f with f | f
      · rw [f]; rfl
      · rw [f]; simp
    have sp : sideInput r 0x70E = 0 := (side_eq _ _ _ (by decide)).trans ((a.keeps (by decide)).trans a.spring)
    rw [collided_eq go sp (fun _ z => ?_) w, a.quiet.2]
    · simp [wall]
    · rcases f with f | f
      · rw [f] at z; exact absurd z (by decide)
      · exact climb_shows f
  · unfold collided; split
    · rfl
    · rw [bgcApply_keep r (by simpa using w), footApply_other _ _ (by simpa using w)]
      exact (bgcPre_other r (fun e => w (by rw [e]; exact in_W.1)) hi).symm

theorem cat_above (y s : UInt8) (h : y < 0xA0) : cat y s < 0xA000 := by unfold cat; bv_decide
theorem below_a5 {p : UInt16} (h : p < 0xA000) : p < 0xA500 := by bv_decide

/-- **`collides`, above the block's row.** -/
theorem collides_above {r : Ram} (h : Above r) {y : X} (hx : readX r = stopped y y.v) (c : Foot) :
    Lands y (placeR r) (airOf r) (footOf (collided r)) ∧ Falls c (airOf r) (footOf (collided r)) ∧ Topped (footOf (collided r)) := by
  obtain ⟨en, go, a⟩ := h.air
  have k {i : UInt16} (n : i ≠ 0x9F) (n1 : i ≠ 0x1D) (n4 : i ≠ 0x490) : collided r i = r i :=
    (h.behind n4).trans ((a.keeps n).trans (bgcPre_other r n1 n4))
  have ev : r 0x57 = y.v := congrArg X.v hx
  have hp : (airOf r).p < 0xA000 := cat_above _ _ h.y
  have hp' : (footOf (collided r)).air.p < 0xA000 := by
    show cat (collided r 0xCE) (collided r 0x416) < 0xA000
    rw [k (by decide) (by decide) (by decide)]; exact cat_above _ _ h.y
  have st : (footOf (collided r)).st ≠ 0 := by
    show collided r 0x1D ≠ 0
    rw [h.behind (by decide), a.keeps (by decide)]; exact st_pre en
  have v9 : collided r 0x9F = bif headBumps cart (bgcPre r) (bgcY (bgcPre r)) then 1 else r 0x9F := by
    rw [h.behind (by decide), a.keeps9]; unfold headSpeed; rw [bgcPre_other r (by decide) (by decide)]
  have no {P : Prop} (q : 0xA500 ≤ (airOf r).p) : P := (u16_absurd (below_a5 hp) q).elim
  refine ⟨⟨?_, fun _ => ⟨below_a5 hp', .inl ?_⟩, fun q => no q, fun q => no q, fun q => no (by bv_decide), fun q => no q, fun q => no q, fun q => no q⟩, ?_, ?_⟩
  · show readX (collided r) = stopped y (collided r 0x57)
    rw [k (by decide) (by decide) (by decide), ev, ← hx]
    unfold readX
    rw [k (i := 0x57) (by decide) (by decide) (by decide), k (i := 0x705) (by decide) (by decide) (by decide), k (i := 0x33) (by decide) (by decide) (by decide),
      k (i := 0x45) (by decide) (by decide) (by decide), k (i := 0x700) (by decide) (by decide) (by decide), k (i := 0x703) (by decide) (by decide) (by decide)]
  · exact (k (i := 0x57) (by decide) (by decide) (by decide)).trans ev
  · have air (w : UInt8) (e : collided r 0x9F = w) : (footOf (collided r)).air = ⟨cat (r 0xCE) (r 0x416), cat w (r 0x433), r 0x709, r 0x70A⟩ := by
      show airOf (collided r) = _
      unfold airOf
      rw [e, k (i := 0xCE) (by decide) (by decide) (by decide), k (i := 0x416) (by decide) (by decide) (by decide), k (i := 0x433) (by decide) (by decide) (by decide),
        k (i := 0x709) (by decide) (by decide) (by decide), k (i := 0x70A) (by decide) (by decide) (by decide)]
    cases hb : headBumps cart (bgcPre r) (bgcY (bgcPre r))
    · exact .air (air _ (by rw [v9, hb]; rfl)) fun z => absurd z st
    · have up : 0x80 ≤ r 0x9F := by
        unfold headBumps headBlocked at hb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have := hb.1.1.2
        rw [bgcPre_other r (by decide) (by decide)] at this; exact this
      refine .bump (by show 0x8000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.2]; exact up) st ?_
      rw [air 1 (by rw [v9, hb]; rfl), cat_one (r 0x9F)]; rfl
  · intro _ q; exact (u16_absurd hp' q).elim

#print axioms collides_above
end Smb.Level.Surface
