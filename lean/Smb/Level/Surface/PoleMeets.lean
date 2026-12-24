import Smb.Level.Surface.PolePure

/-!
# The collision of a step at the foot of the flagpole, for all values

`r` is the state at `$B15A`. `collided r` is the closed form `bgcApply r`; where a lower side probe finds the pole, which `bgcApply` does not cover, it is the state
behind his feet (`onPole`). `collides`: with the map `Base`, at pixels 3136 to 3199 and heights `$A0` to `$B4`, it does what `Lands`, `Falls` and `Topped` say.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb
set_option maxRecDepth 12000

/-- What is asked of the state at `$B15A`. -/
structure Ready (r : Ram) : Prop where
  map : Base r
  page : r 0x6D = 0x0C
  x1 : 0x40 ≤ r 0x86
  x2 : r 0x86 < 0x80
  y1 : 0xA0 ≤ r 0xCE
  y2 : r 0xCE ≤ 0xB4
  dn : 0xB0 ≤ r 0xCE → r 0x9F < 0x80
  spring : r 0x70E = 0
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  screen : r 0xB5 = 1
  live : r 0x716 = 0
  engine : r 0x0E = 8

/-! ## The tiles -/

theorem cell_in0 (x y dx dy : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y < 0xCF) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) :
    footing (cellAt x y dx dy) = true := by
  unfold footing cellAt; bv_decide

theorem read0 {q : Ram} (b : Base q) (p : q 0x6D = 0x0C) (x1 : 0x40 ≤ q 0x86) (x2 : q 0x86 < 0x80) (y1 : 0xA0 ≤ q 0xCE) (y2 : q 0xCE < 0xCF) {k dx dy : UInt8}
    (ex : bbXAdd cart k = dx) (ey : bbYAdd cart k = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) : bbTile cart q 0 k = tileAt (q 0x86) (q 0xCE) dx dy := by
  subst ex ey
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  have cell := b _ (cell_in0 _ _ _ _ x1 x2 y1 y2 hx hy)
  unfold tileAt
  rw [← cell]
  have e : cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) = bbAddr cart q 0 k &&& 0x7FF := by
    rw [← ex, ← ey]; unfold cellAt; rw [← p, ← ep]; rfl
  rw [e]; rfl

/-- The box: how far down his head and his upper side probes are. -/
def headDy (yb : UInt8) : UInt8 := if yb = 0 then 4 else 0x12
def sideDy (yb : UInt8) : UInt8 := if yb = 0 then 8 else 0x18

theorem adders0 : ([0, 2] : List UInt8).all (fun y => decide (
    (bbXAdd cart (bbOffset cart y) = 8 ∧ bbYAdd cart (bbOffset cart y) = headDy y) ∧
    (bbXAdd cart (bbOffset cart y + 1) = 3 ∧ bbYAdd cart (bbOffset cart y + 1) = 0x20) ∧
    (bbXAdd cart (bbOffset cart y + 2) = 0x0C ∧ bbYAdd cart (bbOffset cart y + 2) = 0x20) ∧
    (bbXAdd cart (bbOffset cart y + 3) = 2 ∧ bbYAdd cart (bbOffset cart y + 3) = sideDy y) ∧
    (bbXAdd cart (bbOffset cart y + 4) = 2 ∧ bbYAdd cart (bbOffset cart y + 4) = 0x18) ∧
    (bbXAdd cart (bbOffset cart y + 5) = 0x0D ∧ bbYAdd cart (bbOffset cart y + 5) = sideDy y) ∧
    (bbXAdd cart (bbOffset cart y + 6) = 0x0D ∧ bbYAdd cart (bbOffset cart y + 6) = 0x18))) = true := by native_decide

theorem box_small (yb : UInt8) (h : yb = 0 ∨ yb = 2) : headDy yb ≤ 0x20 ∧ sideDy yb ≤ 0x20 ∧ (headDy yb = 4 ∨ headDy yb = 0x12) ∧
    ((headDy yb = 4 ∧ sideDy yb = 8) ∨ (headDy yb = 0x12 ∧ sideDy yb = 0x18)) := by
  rcases h with rfl | rfl <;> decide

/-! ## Head and feet -/

/-- The cells the head and feet are checked with. -/
structure Feet (q : Ram) (yb : UInt8) : Prop where
  map : Base q
  page : q 0x6D = 0x0C
  x1 : 0x40 ≤ q 0x86
  x2 : q 0x86 < 0x80
  y1 : 0xA0 ≤ q 0xCE
  y2 : q 0xCE ≤ 0xB4
  spring : q 0x70E = 0
  size : q 0x754 ≤ 1
  crouch : q 0x714 = 0 ∨ q 0x754 = 0
  box : yb = 0 ∨ yb = 2

theorem y_low (y : UInt8) (h : y ≤ 0xB4) : y < 0xCF := by bv_decide
theorem over20' (c e : UInt8) (h : 0xA0 ≤ c) (he : e ≤ 0x20) : e ≤ c := by bv_decide

theorem probed0 {q : Ram} (size : q 0x754 ≤ 1) (crouch : q 0x714 = 0 ∨ q 0x754 = 0) (hy : 0xA0 ≤ q 0xCE) : headProbed cart q = true := by
  have h := index_small _ _ size crouch
  obtain ⟨e0, e1⟩ := extents
  unfold headProbed
  refine decide_eq_true ?_
  rcases h with h | h <;> rw [h]
  · exact over20' _ _ hy e0
  · exact over20' _ _ hy e1

theorem head_tiles {t : UInt8} (x y d : UInt8) (h : t = tileAt x y 8 d) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) (hd : d = 4 ∨ d = 0x12) :
    t = 0 ∨ t = 0x25 ∨ t = 0x61 := by
  subst h; unfold tileAt poleMap cellAt; bv_decide
theorem foot_tiles {t : UInt8} (x y : UInt8) (h : t = poleFoot x y) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) :
    t = 0 ∨ t = 0x54 ∨ t = 0x61 := by
  subst h; unfold poleFoot tileAt poleMap cellAt; bv_decide

theorem Feet.tile {q : Ram} {yb : UInt8} (f : Feet q yb) {k dx dy : UInt8} (e : bbXAdd cart k = dx ∧ bbYAdd cart k = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) :
    bbTile cart q 0 k = tileAt (q 0x86) (q 0xCE) dx dy := read0 f.map f.page f.x1 f.x2 f.y1 (y_low _ f.y2) e.1 e.2 hx hy

theorem box_mem {yb : UInt8} (h : yb = 0 ∨ yb = 2) : yb ∈ ([0, 2] : List UInt8) := by rcases h with rfl | rfl <;> decide

theorem Feet.head {q : Ram} {yb : UInt8} (f : Feet q yb) : headSpeed cart q yb = poleHead (q 0x86) (q 0xCE) (q 0x9F) (headDy yb) := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem f.box))
  have b := box_small yb f.box
  have t : headTile cart q yb = tileAt (q 0x86) (q 0xCE) 8 (headDy yb) := f.tile a.1 (by decide) b.1
  have h := head_tiles _ _ _ t f.x1 f.x2 f.y1 f.y2 b.2.2.1
  unfold headSpeed headBumps headBlocked poleHead poleBump
  rw [← t]
  simp only [probed0 f.size f.crouch f.y1]
  rcases h with h | h | h <;> rw [h]
  · rfl
  · have s : solidTile 0x25 = true := by decide
    have c : coinTile 0x25 = false := by decide
    simp only [s, c, Bool.true_or, Bool.and_true, Bool.true_and, Bool.not_false]
  · have s : solidTile 0x61 = true := by decide
    have c : coinTile 0x61 = false := by decide
    simp only [s, c, Bool.true_or, Bool.and_true, Bool.true_and, Bool.not_false]

theorem Feet.solid {q : Ram} {yb : UInt8} (f : Feet q yb) : footSolid cart q yb = poleSolid (q 0x86) (q 0xCE) (q 0x9F) (headDy yb) := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem f.box))
  have t : footTile cart q yb = poleFoot (q 0x86) (q 0xCE) := by
    unfold footTile footTileL footTileR poleFoot
    rw [f.tile a.2.1 (by decide) (by decide), f.tile a.2.2.1 (by decide) (by decide)]
  have h := foot_tiles _ _ t f.x1 f.x2 f.y1 f.y2
  unfold footSolid footProbed poleSolid
  simp only [f.head, ← t, decide_eq_true (y_low _ f.y2), f.spring]
  rcases h with h | h | h <;> rw [h]
  · rfl
  · have c : climbable 0x54 = false := by decide
    simp only [c]; simp
  · have c : climbable 0x61 = false := by decide
    simp only [c]; simp

theorem Feet.lands {q : Ram} {yb : UInt8} (f : Feet q yb) : lands cart q yb = poleLands (q 0x86) (q 0xCE) (q 0x9F) (headDy yb) := by
  unfold Smb.Routine.lands poleLands; rw [f.solid]
theorem Feet.stops {q : Ram} {yb : UInt8} (f : Feet q yb) : impeded cart q yb = poleStops (q 0x86) (q 0xCE) (q 0x9F) (headDy yb) := by
  unfold impeded poleStops; rw [f.solid]

/-! ## His sides -/

/-- The wall the side check stops him at: `sideOf`, 0 if it finds none or the pole. -/
def wallOf (s : Ram) : UInt8 := bif sideHitProbe cart s != 0 && !climbable (sideTile cart s (sideHitProbe cart s)) then sideOf cart s else 0

theorem side_high (h : UInt8) (a : 0xA0 ≤ h) (b : h ≤ 0xB4) : ¬ 0xE4 ≤ h ∧ 0x20 ≤ h ∧ ¬ h < 8 ∧ ¬ 0xD0 ≤ h := by bv_decide
theorem up_climb {t : UInt8} (h : upperHit t = true) : climbable t = false := by
  unfold upperHit at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.2

theorem side_wall {s : Ram} {x y yb : UInt8} (b : Base s) (p : s 0x6D = 0x0C) (ex : s 0x86 = x) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (ey : s 0xCE = y) (y1 : 0xA0 ≤ y)
    (y2 : y ≤ 0xB4) (eb : s 0xEB = bbOffset cart yb) (box : yb = 0 ∨ yb = 2) : wallOf s = poleSide x y (sideDy yb) := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem box))
  have d := (box_small yb box).2.1
  subst ex ey
  have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart yb + k) = dx ∧ bbYAdd cart (bbOffset cart yb + k) = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) :
      sideTile cart s k = tileAt (s 0x86) (s 0xCE) dx dy := by
    unfold sideTile; rw [eb]; exact read0 b p x1 x2 y1 (y_low _ y2) e.1 e.2 hx hy
  have t3 := rd a.2.2.2.1 (by decide) d
  have t4 := rd a.2.2.2.2.1 (by decide) (by decide)
  have t5 := rd a.2.2.2.2.2.1 (by decide) d
  have t6 := rd a.2.2.2.2.2.2 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4⟩ := side_high _ y1 y2
  have hp : sideHitProbe cart s = bif upperHit (sideTile cart s 3) then 3 else bif sideTile cart s 4 != 0 then 4 else bif upperHit (sideTile cart s 5) then 5
      else bif sideTile cart s 6 != 0 then 6 else 0 := by
    unfold sideHitProbe
    simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_false h3, decide_eq_false h4, Bool.cond_false, Bool.true_and, Bool.or_self]
  unfold wallOf sideOf poleSide
  rw [hp, ← t3, ← t4, ← t5, ← t6]
  cases u3 : upperHit (sideTile cart s 3)
  · cases u4 : sideTile cart s 4 != 0
    · cases u5 : upperHit (sideTile cart s 5)
      · cases u6 : sideTile cart s 6 != 0
        · rfl
        · cases c : climbable (sideTile cart s 6) <;> simp only [Bool.cond_false, Bool.cond_true, c] <;> rfl
      · simp only [Bool.cond_false, Bool.cond_true, up_climb u5]; rfl
    · cases c : climbable (sideTile cart s 4) <;> simp only [Bool.cond_false, Bool.cond_true, c] <;> rfl
  · simp only [Bool.cond_true, up_climb u3]; rfl

/-! ## The state behind the collision -/

/-- His sides find the pole. -/
def onPole (r : Ram) : Bool :=
  !impeded cart (bgcPre r) (bgcY (bgcPre r)) && sideHitProbe cart (sideInput r) != 0 && climbable (sideTile cart (sideInput r) (sideHitProbe cart (sideInput r)))

def collided (r : Ram) : Ram := if onPole r = true then footApply (bgcPre r) (bgcY (bgcPre r)) else bgcApply r

theorem five (a b c d e f : Bool) : let k : UInt8 := bif a then 0 else bif b then 3 else bif c then 0 else bif d then 4 else bif e then 5 else bif f then 6 else 0
    k = 0 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem side_tile {s : Ram} {yb : UInt8} (b : Base s) (p : s 0x6D = 0x0C) (x1 : 0x40 ≤ s 0x86) (x2 : s 0x86 < 0x80) (y1 : 0xA0 ≤ s 0xCE)
    (y2 : s 0xCE ≤ 0xB4) (eb : s 0xEB = bbOffset cart yb) (box : yb = 0 ∨ yb = 2) (h : (sideHitProbe cart s != 0) = true) :
    hiddenBlock (sideTile cart s (sideHitProbe cart s)) = false := by
  have a := of_decide_eq_true (List.all_eq_true.1 adders0 yb (box_mem box))
  have d := (box_small yb box).2.1
  have rd {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart yb + k) = dx ∧ bbYAdd cart (bbOffset cart yb + k) = dy) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) :
      hiddenBlock (sideTile cart s k) = false := by
    unfold sideTile
    rw [eb, read0 b p x1 x2 y1 (y_low _ y2) e.1 e.2 hx hy]
    unfold tileAt
    rcases pole_tiles (cellAt (s 0x86) (s 0xCE) dx dy) with t | t | t | t <;> rw [t] <;> decide
  have t3 := rd a.2.2.2.1 (by decide) d
  have t4 := rd a.2.2.2.2.1 (by decide) (by decide)
  have t5 := rd a.2.2.2.2.2.1 (by decide) d
  have t6 := rd a.2.2.2.2.2.2 (by decide) (by decide)
  have which : sideHitProbe cart s = 0 ∨ sideHitProbe cart s = 3 ∨ sideHitProbe cart s = 4 ∨ sideHitProbe cart s = 5 ∨ sideHitProbe cart s = 6 := by
    unfold sideHitProbe; exact five _ _ _ _ _ _
  rcases which with w | w | w | w | w
  · rw [w] at h; exact absurd h (by decide)
  · rw [w]; exact t3
  · rw [w]; exact t4
  · rw [w]; exact t5
  · rw [w]; exact t6

/-- The two cases as one. -/
theorem collided_eq {r : Ram} (go : bgcGo r = true) (sp : sideInput r 0x70E = 0)
    (nh : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false → (sideHitProbe cart (sideInput r) != 0) = true →
      hiddenBlock (sideTile cart (sideInput r) (sideHitProbe cart (sideInput r))) = false)
    {i : UInt16} (hi : bgcW.contains i = true) :
    collided r i = (if impeded cart (bgcPre r) (bgcY (bgcPre r)) = true then footApply (bgcPre r) (bgcY (bgcPre r)) i
      else if wallOf (sideInput r) = 0 then footApply (bgcPre r) (bgcY (bgcPre r)) i
      else impedeRam (wallOf (sideInput r)) (footApply (bgcPre r) (bgcY (bgcPre r))) i) := by
  have one : sideOf cart (sideInput r) ≠ 0 := by unfold sideOf; cases decide (sideHitProbe cart (sideInput r) < 5) <;> decide
  have raw : bgcApply r i = bgcRaw r i := by unfold bgcApply; rw [hi]; rfl
  have rw' : bgcRaw r = if impeded cart (bgcPre r) (bgcY (bgcPre r)) = true then footApply (bgcPre r) (bgcY (bgcPre r))
      else if sideBlocks cart (sideInput r) = true then impedeRam (sideOf cart (sideInput r)) (footApply (bgcPre r) (bgcY (bgcPre r)))
      else footApply (bgcPre r) (bgcY (bgcPre r)) := by
    unfold bgcRaw
    simp only [go, Bool.not_true, Bool.cond_false]
    show (bif impeded cart (bgcPre r) (bgcY (bgcPre r)) then _ else bif sideBlocks cart (sideInput r) then impedeRam (sideOf cart (sideInput r)) _ else _) = _
    cases impeded cart (bgcPre r) (bgcY (bgcPre r)) <;> cases sideBlocks cart (sideInput r) <;> rfl
  unfold collided onPole wallOf
  cases imp : impeded cart (bgcPre r) (bgcY (bgcPre r))
  · cases h0 : sideHitProbe cart (sideInput r) != 0
    · have nb : sideBlocks cart (sideInput r) = false := by unfold sideBlocks; rw [h0]; rfl
      simp [raw, rw', imp, nb]
    · cases c : climbable (sideTile cart (sideInput r) (sideHitProbe cart (sideInput r)))
      · have bl : sideBlocks cart (sideInput r) = true := by
          unfold sideBlocks blocksSide springBusy
          rw [h0, nh imp h0, sp]; simp
        simp [raw, rw', imp, bl, one]
      · simp
  · simp [raw, rw', imp]

/-! ## The cells behind it -/

theorem impede_any (w x v : UInt8) (f : Ram) (h6 : f 0x6D = 0x0C) (h8 : f 0x86 = x) (h5 : f 0x57 = v) (x1 : 0x40 ≤ x) (x2 : x < 0x80) :
    let p := bif w == 1 then v &&& 0x80 == 0 else (v - 1) &&& 0x80 != 0
    impedeRam w f 0x6D = 0x0C ∧ impedeRam w f 0x86 = (bif p then (bif w == 1 then x - 1 else x + 1) else x) ∧ impedeRam w f 0x57 = (bif p then 0 else v) := by
  have e1 : ((0x6D : UInt16) == 0x490) = false ∧ ((0x6D : UInt16) == 0x57) = false ∧ ((0x6D : UInt16) == 0x785) = false ∧ ((0x6D : UInt16) == 0x86) = false := by decide
  have e2 : ((0x86 : UInt16) == 0x490) = false ∧ ((0x86 : UInt16) == 0x57) = false ∧ ((0x86 : UInt16) == 0x785) = false := by decide
  have e3 : ((0x57 : UInt16) == 0x490) = false := by decide
  unfold impedeRam impedeInto
  simp only [h6, h8, h5, e1, e2, e3, BEq.rfl, Bool.cond_false, Bool.cond_true]
  refine ⟨?_, ?_, trivial⟩
  · cases w == 1 <;> cases v &&& 0x80 == 0 <;> cases (v - 1) &&& 0x80 != 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> bv_decide
  · cases w == 1 <;> cases v &&& 0x80 == 0 <;> cases (v - 1) &&& 0x80 != 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> bv_decide

/-- What `collided` leaves, as `Pole*` of the cells before it. -/
structure Behind (r : Ram) (hd sd : UInt8) : Prop where
  page : collided r 0x6D = 0x0C
  x : collided r 0x86 = poleX (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd
  v : collided r 0x57 = bif polePush (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd then 0 else r 0x57
  y : collided r 0xCE = poleY (r 0x86) (r 0xCE) (r 0x9F) hd
  vy : collided r 0x9F = bif poleLands (r 0x86) (r 0xCE) (r 0x9F) hd then 0 else poleHead (r 0x86) (r 0xCE) (r 0x9F) hd
  frac : collided r 0x433 = bif poleLands (r 0x86) (r 0xCE) (r 0x9F) hd then 0 else r 0x433
  st : if poleLands (r 0x86) (r 0xCE) (r 0x9F) hd = true then collided r 0x1D = 0 else collided r 0x1D ≠ 0
  keep : ∀ i, bgcW.contains i = false → collided r i = r i

theorem st_pre {r : Ram} (e : bgcEnter r = true) : bgcPre r 0x1D ≠ 0 := by
  unfold bgcPre
  simp only [e, BEq.rfl, Bool.and_self, Bool.cond_true]
  cases r 0x704 != 0 <;> simp only [Bool.cond_false, Bool.cond_true]
  · by_cases a : r 0x1D = 0
    · rw [a]; decide
    · cases (r 0x1D == 0 || r 0x1D == 3) <;> simp only [Bool.cond_false, Bool.cond_true]
      · exact a
      · decide
  · decide

theorem and_high (y : UInt8) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) : 0xA0 ≤ y &&& 0xF0 ∧ y &&& 0xF0 ≤ 0xB4 := by bv_decide

/-- The states his head and feet, and his sides, are checked in. -/
theorem Ready.states {r : Ram} (h : Ready r) : Feet (bgcPre r) (bgcY (bgcPre r)) ∧ (impeded cart (bgcPre r) (bgcY (bgcPre r)) = false →
    Base (sideInput r) ∧ sideInput r 0x6D = 0x0C ∧ sideInput r 0x86 = r 0x86 ∧ 0xA0 ≤ sideInput r 0xCE ∧ sideInput r 0xCE ≤ 0xB4 ∧
      sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r))) := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [h.live, h.engine]; decide
  have go : bgcGo r = true := by unfold bgcGo; rw [en, h.screen, decide_eq_true (y_low _ h.y2)]; rfl
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := by
    unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), h.dry]
    cases (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0)
    · exact .inl rfl
    · exact .inr rfl
  have q6 := o (i := 0x6D) (by decide) (by decide)
  have q8 := o (i := 0x86) (by decide) (by decide)
  have qc := o (i := 0xCE) (by decide) (by decide)
  have q9 := o (i := 0x9F) (by decide) (by decide)
  have q5 := o (i := 0x57) (by decide) (by decide)
  have q4 := o (i := 0x45) (by decide) (by decide)
  have qf := o (i := 0x433) (by decide) (by decide)
  have qe := o (i := 0x70E) (by decide) (by decide)
  have qs := o (i := 0x754) (by decide) (by decide)
  have qd := o (i := 0x714) (by decide) (by decide)
  have qb : Base (bgcPre r) := fun a ha => by
    rw [o (footing_out a ha).2.2.1 (footing_out a ha).2.2.2]; exact h.map a ha
  have ft : Feet (bgcPre r) (bgcY (bgcPre r)) := ⟨qb, q6.trans h.page, by rw [q8]; exact h.x1, by rw [q8]; exact h.x2, by rw [qc]; exact h.y1, by rw [qc]; exact h.y2,
    qe.trans h.spring, by rw [qs]; exact h.size, by rw [qd, qs]; exact h.crouch, box⟩
  have L := ft.lands
  have I := ft.stops
  have H := ft.head
  rw [q8, qc, q9] at L I H
  have qt := st_pre en
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have sce : sideInput r 0xCE = footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE := sideRam_CE _ _
  have ssp : sideInput r 0x70E = 0 := by
    refine (side_eq _ _ _ (by decide)).trans ?_
    rw [footApply_other _ _ (by decide)]; exact qe.trans h.spring
  have sb : Base (sideInput r) := fun a ha => by
    have w := footing_out a ha
    unfold sideInput bgcSideRam
    rw [w.2.1, Bool.cond_false, footApply_other _ _ w.1]; exact qb a ha
  have fce : footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE = poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) := by
    rw [foot_CE, L, qc]; rfl
  have yy : 0xA0 ≤ poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) ∧ poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) ≤ 0xB4 := by
    unfold poleY
    cases poleLands (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r)))
    · exact ⟨h.y1, h.y2⟩
    · exact and_high _ h.y1 h.y2
  have side (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) : sideInput r 0x6D = 0x0C ∧ sideInput r 0x86 = r 0x86 := by
    have fx := foot_place _ _ imp
    exact ⟨(side_eq _ _ _ place_eb.1).trans ((fx _ (.inl rfl)).trans (q6.trans h.page)), (side_eq _ _ _ place_eb.2).trans ((fx _ (.inr rfl)).trans q8)⟩
  exact ⟨ft, fun imp => ⟨sb, (side imp).1, (side imp).2, by rw [sce, fce]; exact yy.1, by rw [sce, fce]; exact yy.2, eb⟩⟩

theorem Ready.behind {r : Ram} (h : Ready r) : ∃ hd sd : UInt8, ((hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) ∧ Behind r hd sd := by
  have en : bgcEnter r = true := by unfold bgcEnter; rw [h.live, h.engine]; decide
  have go : bgcGo r = true := by unfold bgcGo; rw [en, h.screen, decide_eq_true (y_low _ h.y2)]; rfl
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := by
    unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), h.dry]
    cases (bgcPre r 0x714 != 0 || bgcPre r 0x754 != 0)
    · exact .inl rfl
    · exact .inr rfl
  have q6 := o (i := 0x6D) (by decide) (by decide)
  have q8 := o (i := 0x86) (by decide) (by decide)
  have qc := o (i := 0xCE) (by decide) (by decide)
  have q9 := o (i := 0x9F) (by decide) (by decide)
  have q5 := o (i := 0x57) (by decide) (by decide)
  have q4 := o (i := 0x45) (by decide) (by decide)
  have qf := o (i := 0x433) (by decide) (by decide)
  have qe := o (i := 0x70E) (by decide) (by decide)
  have qs := o (i := 0x754) (by decide) (by decide)
  have qd := o (i := 0x714) (by decide) (by decide)
  have qb : Base (bgcPre r) := fun a ha => by
    rw [o (footing_out a ha).2.2.1 (footing_out a ha).2.2.2]; exact h.map a ha
  have ft : Feet (bgcPre r) (bgcY (bgcPre r)) := ⟨qb, q6.trans h.page, by rw [q8]; exact h.x1, by rw [q8]; exact h.x2, by rw [qc]; exact h.y1, by rw [qc]; exact h.y2,
    qe.trans h.spring, by rw [qs]; exact h.size, by rw [qd, qs]; exact h.crouch, box⟩
  have L := ft.lands
  have I := ft.stops
  have H := ft.head
  rw [q8, qc, q9] at L I H
  have qt := st_pre en
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have sce : sideInput r 0xCE = footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE := sideRam_CE _ _
  have ssp : sideInput r 0x70E = 0 := by
    refine (side_eq _ _ _ (by decide)).trans ?_
    rw [footApply_other _ _ (by decide)]; exact qe.trans h.spring
  have sb : Base (sideInput r) := fun a ha => by
    have w := footing_out a ha
    unfold sideInput bgcSideRam
    rw [w.2.1, Bool.cond_false, footApply_other _ _ w.1]; exact qb a ha
  have fce : footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE = poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) := by
    rw [foot_CE, L, qc]; rfl
  have yy : 0xA0 ≤ poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) ∧ poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r))) ≤ 0xB4 := by
    unfold poleY
    cases poleLands (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r)))
    · exact ⟨h.y1, h.y2⟩
    · exact and_high _ h.y1 h.y2
  have side (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) : sideInput r 0x6D = 0x0C ∧ sideInput r 0x86 = r 0x86 := by
    have fx := foot_place _ _ imp
    exact ⟨(side_eq _ _ _ place_eb.1).trans ((fx _ (.inl rfl)).trans (q6.trans h.page)), (side_eq _ _ _ place_eb.2).trans ((fx _ (.inr rfl)).trans q8)⟩
  have ce := @collided_eq r go ssp (fun imp z => by
    obtain ⟨a, b⟩ := side imp
    exact side_tile sb a (by rw [b]; exact h.x1) (by rw [b]; exact h.x2) (by rw [sce, fce]; exact yy.1) (by rw [sce, fce]; exact yy.2) eb box z)
  have wall (imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false) : wallOf (sideInput r) =
      poleSide (r 0x86) (poleY (r 0x86) (r 0xCE) (r 0x9F) (headDy (bgcY (bgcPre r)))) (sideDy (bgcY (bgcPre r))) := by
    obtain ⟨a, b⟩ := side imp
    exact side_wall sb a b h.x1 h.x2 (sce.trans fce) yy.1 yy.2 eb box
  -- the cells the pushes leave alone
  have same {i : UInt16} (hi : bgcW.contains i = true) (n : (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D || i == 0) = false) :
      collided r i = footApply (bgcPre r) (bgcY (bgcPre r)) i := by
    rw [ce hi]; split
    · rfl
    · split
      · rfl
      · exact impedeRam_other _ _ n
  -- the place and the speed
  have moved : collided r 0x6D = 0x0C ∧
      collided r 0x86 = poleX (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) (headDy (bgcY (bgcPre r))) (sideDy (bgcY (bgcPre r))) ∧
      collided r 0x57 = bif polePush (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) (headDy (bgcY (bgcPre r))) (sideDy (bgcY (bgcPre r))) then 0 else r 0x57 := by
    rw [ce (by decide), ce (by decide), ce (by decide)]
    unfold poleX polePush poleWall
    rw [← I]
    cases imp : impeded cart (bgcPre r) (bgcY (bgcPre r))
    · rw [← wall imp]
      have f5 : footApply (bgcPre r) (bgcY (bgcPre r)) 0x57 = r 0x57 := by
        unfold footApply; simp [imp, q5]
      have f6 := (foot_place _ _ imp 0x6D (.inl rfl)).trans (q6.trans h.page)
      have f8 := (foot_place _ _ imp 0x86 (.inr rfl)).trans q8
      by_cases w : wallOf (sideInput r) = 0
      · simp [w, f5, f6, f8]
      · have p := impede_any (wallOf (sideInput r)) (r 0x86) (r 0x57) _ f6 f8 f5 h.x1 h.x2
        have nz : (wallOf (sideInput r) != 0) = true := by simpa using w
        simp only [w, nz, Bool.false_eq_true, ite_false, Bool.false_or, Bool.cond_false, Bool.true_and]
        exact p
    · have f (i : UInt16) (hi : i = 0x6D ∨ i = 0x86 ∨ i = 0x57) : footApply (bgcPre r) (bgcY (bgcPre r)) i = impedeRam (r 0x45) (bgcPre r) i := by
        unfold footApply; rcases hi with rfl | rfl | rfl <;> simp [imp, q4]
      rw [f _ (.inl rfl), f _ (.inr (.inl rfl)), f _ (.inr (.inr rfl))]
      have p := impede_any (r 0x45) (r 0x86) (r 0x57) (bgcPre r) (q6.trans h.page) q8 q5 h.x1 h.x2
      simp only [ite_true, Bool.true_or, Bool.true_and, Bool.cond_true]
      exact p
  refine ⟨headDy (bgcY (bgcPre r)), sideDy (bgcY (bgcPre r)), (box_small _ box).2.2.2, moved.1, moved.2.1, moved.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same (by decide) (by decide), fce]
  · rw [same (by decide) (by decide), ← L, ← H]; unfold footApply; simp
  · rw [same (by decide) (by decide), ← L, ← qf]; unfold footApply; simp
  · rw [same (by decide) (by decide), ← L]
    have sh : springHold cart (bgcPre r) (bgcY (bgcPre r)) = false := by
      unfold springHold; rw [qe, h.spring]; simp
    unfold footApply
    cases lands cart (bgcPre r) (bgcY (bgcPre r))
    · simpa [sh] using qt
    · simp
  · intro i hi
    unfold collided
    split
    · rw [footApply_other _ _ hi]
      refine o ?_ ?_ <;> (rintro rfl; exact absurd hi (by decide))
    · exact bgcApply_keep r hi

#print axioms Ready.behind
end Smb.Level.Surface
