import Smb.Sim.SideClimbModel

/-!
# How low he can take hold of the flagpole

About the closed form of the collision with the level. `Grabs r k`: from the state `r` at `$B15A` the routine gets to the part that puts him on the
pole, by the lower probe `k` (4: left, 6: right). The conditions are those of `SideClimb.Guard` without `$0E` = 5.

`low_grab`: if he is held at a height of `$A5` or more, the height is `$A5` to `$A7`, he was rising (`$9F` at least `$80`), and his pixel was 3158, 3159,
3176 or 3177. When he does not rise, the check of his feet finds the pole's base block first. At pixels 3160, 3161, 3174 and 3175 his head is in the pole,
which ends the rise.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb
set_option maxRecDepth 12000

structure Grabs (r : Ram) (k : UInt8) : Prop where
  go : bgcGo r = true
  imp : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false
  branch : Branch (sideInput r) cart k
  near : window (sideInput r) = true

/-- Rows 8 to 12 of columns 196 to 200. -/
def footing (a : UInt16) : Bool := a &&& 0xFF00 == 0x500 && 0x80 ≤ a &&& 0xFF && a &&& 0xFF < 0xD0 && 4 ≤ a &&& 0xF && a &&& 0xF ≤ 8
/-- The pole in rows 8 and 9 of column 198, its base block in row 10, the floor in rows 11 and 12. -/
def poleMap (a : UInt16) : UInt8 :=
  bif 0xB0 ≤ a &&& 0xFF then 0x54 else bif a &&& 0xF == 6 then (bif 0xA0 ≤ a &&& 0xFF then 0x61 else 0x25) else 0
def Base (r : Ram) : Prop := ∀ a, footing a = true → r a = poleMap a

/-- The cell a probe at (`x + dx`, `y + dy`) reads on page `$0C`. -/
def cellAt (x y dx dy : UInt8) : UInt16 :=
  (((0x05 : UInt16) <<< 8 ||| (((((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4) |||
      ((dx + x) >>> 4)) &&& 0x0F) + (bif ((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 |||
      ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0)).toUInt16) + (((y + dy) &&& 0xF0) - 0x20).toUInt16) &&& 0x7FF

theorem cell_in (x y dx dy : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y < 0xCF) (hx : dx ≤ 0x0D) (hy : dy ≤ 0x20) :
    footing (cellAt x y dx dy) = true := by
  unfold footing cellAt; bv_decide

theorem read {q : Ram} (b : Base q) (p : q 0x6D = 0x0C) (x1 : 0x40 ≤ q 0x86) (x2 : q 0x86 < 0x80) (y1 : 0xA5 ≤ q 0xCE) (y2 : q 0xCE < 0xCF) {k : UInt8}
    (hx : bbXAdd cart k ≤ 0x0D) (hy : bbYAdd cart k ≤ 0x20) : bbTile cart q 0 k = poleMap (cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k)) := by
  have ex : bbXPos q 0 = q 0x86 := by unfold bbXPos; exact congrArg q (by decide)
  have ey : bbYPos q 0 = q 0xCE := by unfold bbYPos; exact congrArg q (by decide)
  have ep : bbPage q 0 = q 0x6D := by unfold bbPage; exact congrArg q (by decide)
  have cell := b _ (cell_in _ _ _ _ x1 x2 y1 y2 hx hy)
  rw [← cell]
  have e : cellAt (q 0x86) (q 0xCE) (bbXAdd cart k) (bbYAdd cart k) = bbAddr cart q 0 k &&& 0x7FF := by
    rw [← ex, ← ey]; unfold cellAt; rw [← p, ← ep]; rfl
  rw [e]; rfl

/-- The adders of his three boxes: head, feet, and the lower probes of the sides. -/
theorem adders : ∀ y : UInt8, y < 3 → bbXAdd cart (bbOffset cart y) = 8 ∧ bbYAdd cart (bbOffset cart y) ≤ 0x12 ∧
    bbXAdd cart (bbOffset cart y + 1) = 3 ∧ bbYAdd cart (bbOffset cart y + 1) = 0x20 ∧
    bbXAdd cart (bbOffset cart y + 2) = 0x0C ∧ bbYAdd cart (bbOffset cart y + 2) = 0x20 ∧
    bbXAdd cart (bbOffset cart y + 4) = 2 ∧ bbYAdd cart (bbOffset cart y + 4) = 0x18 ∧
    bbXAdd cart (bbOffset cart y + 6) = 0x0D ∧ bbYAdd cart (bbOffset cart y + 6) = 0x18 := by
  have h : ([0, 1, 2] : List UInt8).all (fun y => decide (bbXAdd cart (bbOffset cart y) = 8 ∧ bbYAdd cart (bbOffset cart y) ≤ 0x12 ∧
    bbXAdd cart (bbOffset cart y + 1) = 3 ∧ bbYAdd cart (bbOffset cart y + 1) = 0x20 ∧
    bbXAdd cart (bbOffset cart y + 2) = 0x0C ∧ bbYAdd cart (bbOffset cart y + 2) = 0x20 ∧
    bbXAdd cart (bbOffset cart y + 4) = 2 ∧ bbYAdd cart (bbOffset cart y + 4) = 0x18 ∧
    bbXAdd cart (bbOffset cart y + 6) = 0x0D ∧ bbYAdd cart (bbOffset cart y + 6) = 0x18)) = true := by native_decide
  intro y hy
  have m : y ∈ ([0, 1, 2] : List UInt8) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; bv_decide
  exact of_decide_eq_true (List.all_eq_true.1 h y m)

def spot (x : UInt8) : Bool := (0x56 ≤ x && x ≤ 0x59) || (0x66 ≤ x && x ≤ 0x69)

/-- What the lower side probe says. -/
theorem side_says (x y dx : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (y1 : 0xA5 ≤ y) (y2 : y < 0xCF) (hd : dx = 2 ∨ dx = 0x0D)
    (w : 6 ≤ x &&& 15 ∧ x &&& 15 < 10) (t : poleMap (cellAt x y dx 0x18) = 0x24 ∨ poleMap (cellAt x y dx 0x18) = 0x25) :
    y ≤ 0xA7 ∧ spot x = true := by
  unfold poleMap cellAt at t; unfold spot; bv_decide

/-- His feet are in the base block. -/
theorem feet_say (x y : UInt8) (s : spot x = true) (y1 : 0xA5 ≤ y) (y2 : y ≤ 0xA7) :
    (bif poleMap (cellAt x y 3 0x20) == 0 then poleMap (cellAt x y 0x0C 0x20) else poleMap (cellAt x y 3 0x20)) = 0x61 := by
  unfold spot at s; unfold poleMap cellAt; bv_decide

/-- And at four of the pixels his head is in the pole. -/
theorem head_says (x y d : UInt8) (s : spot x = true) (y1 : 0xA5 ≤ y) (y2 : y ≤ 0xA7) (hd : d ≤ 0x12)
    (n : x ≠ 0x56 ∧ x ≠ 0x57 ∧ x ≠ 0x68 ∧ x ≠ 0x69) : poleMap (cellAt x y 8 d) = 0x25 := by
  unfold spot at s; unfold poleMap cellAt; bv_decide

theorem extents : cart ((0xDC62 + (0 : UInt8).toUInt16) &&& 0x7FFF) ≤ 0x20 ∧ cart ((0xDC62 + (1 : UInt8).toUInt16) &&& 0x7FFF) ≤ 0x20 := by native_decide

theorem index_small (a b : UInt8) (size : a ≤ 1) (crouch : b = 0 ∨ a = 0) :
    a + (bif b == 0 then 0 else 1) = 0 ∨ a + (bif b == 0 then 0 else 1) = 1 := by bv_decide
theorem over20 (c e : UInt8) (h : 0xA5 ≤ c) (he : e ≤ 0x20) : e ≤ c := by bv_decide
theorem spot_range (x : UInt8) (s : spot x = true) : 0x40 ≤ x ∧ x < 0x80 := by unfold spot at s; bv_decide
theorem deep_row (c : UInt8) (y1 : 0xA5 ≤ c) (y2 : c ≤ 0xA7) : c < 0xCF ∧ 5 ≤ c &&& 0x0F ∧ 4 ≤ c &&& 0x0F := by bv_decide
theorem up_of (v : UInt8) (h : ¬ v < 0x80) : 0x80 ≤ v := by bv_decide
theorem dy_small (d : UInt8) (h : d ≤ 0x12) : d ≤ 0x20 := by bv_decide
theorem landed_row (c : UInt8) (low : 0xA5 ≤ c &&& 0xF0) (high : c &&& 0xF0 ≤ 0xA7) : False := by bv_decide
theorem one_low : ¬ (¬ (1 : UInt8) < 0x80) := by decide
theorem footing_out (a : UInt16) (ha : footing a = true) : bgcW.contains a = false ∧ (a == 0xEB) = false ∧ a ≠ 0x1D ∧ a ≠ 0x490 := by
  revert ha; unfold footing; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide

theorem probed {q : Ram} (size : q 0x754 ≤ 1) (crouch : q 0x714 = 0 ∨ q 0x754 = 0) (hy : 0xA5 ≤ q 0xCE) : headProbed cart q = true := by
  have h := index_small _ _ size crouch
  obtain ⟨e0, e1⟩ := extents
  unfold headProbed
  refine decide_eq_true ?_
  rcases h with h | h <;> rw [h]
  · exact over20 _ _ hy e0
  · exact over20 _ _ hy e1

/-- The foot check with his feet deep in the base block: he passes only while he rises, his head free. -/
theorem rises {q : Ram} {y : UInt8} (hy : y < 3) (b : Base q) (p : q 0x6D = 0x0C) (s : spot (q 0x86) = true) (y1 : 0xA5 ≤ q 0xCE) (y2 : q 0xCE ≤ 0xA7)
    (spring : q 0x70E = 0) (size : q 0x754 ≤ 1) (crouch : q 0x714 = 0 ∨ q 0x754 = 0) (imp : impeded cart q y = false) :
    0x80 ≤ q 0x9F ∧ (q 0x86 = 0x56 ∨ q 0x86 = 0x57 ∨ q 0x86 = 0x68 ∨ q 0x86 = 0x69) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, _⟩ := adders y hy
  obtain ⟨x1, x2⟩ := spot_range _ s
  obtain ⟨y3, d5, d4⟩ := deep_row _ y1 y2
  have foot : footTile cart q y = 0x61 := by
    unfold footTile footTileL footTileR
    rw [read b p x1 x2 y1 y3 (by rw [a3]; decide) (by rw [a4]; decide), read b p x1 x2 y1 y3 (by rw [a5]; decide) (by rw [a6]; decide), a3, a4, a5, a6]
    exact feet_say _ _ s y1 y2
  have deep : decide (5 ≤ q 0xCE &&& 0x0F) = true := decide_eq_true d5
  have near : decide (q 0xCE < 0xCF) = true := decide_eq_true y3
  have rise : decide (headSpeed cart q y < 0x80) = false := by
    unfold impeded footSolid footProbed at imp
    have c : climbable 0x61 = false := by decide
    simp only [foot, deep, near, c, spring, Bool.and_true, Bool.true_and, Bool.not_false, BEq.rfl] at imp
    simpa using imp
  have rise : ¬ headSpeed cart q y < 0x80 := of_decide_eq_false rise
  unfold headSpeed at rise
  cases hb : headBumps cart q y
  · rw [hb, Bool.cond_false] at rise
    have up : 0x80 ≤ q 0x9F := up_of _ rise
    refine ⟨up, Decidable.byContradiction fun n => ?_⟩
    simp only [not_or] at n
    have t : headTile cart q y = 0x25 := by
      unfold headTile
      rw [read b p x1 x2 y1 y3 (by rw [a1]; decide) (dy_small _ a2), a1]
      exact head_says _ _ _ s y1 y2 a2 n
    have four : decide (4 ≤ q 0xCE &&& 0x0F) = true := decide_eq_true d4
    have f1 : coinTile 0x25 = false := by decide
    have f2 : solidTile 0x25 = true := by decide
    unfold headBumps headBlocked at hb
    simp only [t, probed size crouch y1, f1, f2, four, decide_eq_true up, Bool.true_or, Bool.and_true, Bool.not_false] at hb
    exact absurd hb (by decide)
  · rw [hb, Bool.cond_true] at rise; exact absurd rise one_low

theorem side_eq (q : Ram) (y : UInt8) (i : UInt16) (h : (i == 0xEB) = false) : bgcSideRam q y i = footApply q y i := by
  unfold bgcSideRam; rw [h, Bool.cond_false]
theorem foot_CE (q : Ram) (y : UInt8) : footApply q y 0xCE = bif lands cart q y then q 0xCE &&& 0xF0 else q 0xCE := by
  have e : ((0xCE : UInt16) == 0x1D) = false := by decide
  unfold footApply; simp only [e, BEq.rfl, Bool.cond_false, Bool.cond_true]
theorem foot_place (q : Ram) (y : UInt8) (imp : impeded cart q y = false) (i : UInt16) (h : i = 0x6D ∨ i = 0x86) : footApply q y i = q i := by
  have n : (i == 0x1D) = false ∧ (i == 0xCE) = false ∧ (i == 0x9F) = false ∧ (i == 0x433) = false ∧ (i == 0x484) = false := by
    rcases h with rfl | rfl <;> decide
  obtain ⟨n1, n2, n3, n4, n5⟩ := n
  unfold footApply; simp only [n1, n2, n3, n4, n5, imp, Bool.or_self, Bool.and_false, Bool.cond_false]
theorem place_eb : ((0x6D : UInt16) == 0xEB) = false ∧ ((0x86 : UInt16) == 0xEB) = false := by decide

/-- **A low grab.** `r` is the state at `$B15A`, `sideInput r` the one his sides are checked in. -/
theorem low_grab {r : Ram} {k : UInt8} (g : Grabs r k) (b : Base r) (p : r 0x6D = 0x0C) (x1 : 0x40 ≤ r 0x86) (x2 : r 0x86 < 0x80) (spring : r 0x70E = 0)
    (size : r 0x754 ≤ 1) (crouch : r 0x714 = 0 ∨ r 0x754 = 0) (low : 0xA5 ≤ sideInput r 0xCE) :
    sideInput r 0xCE = r 0xCE ∧ r 0xCE ≤ 0xA7 ∧ 0x80 ≤ r 0x9F ∧ (r 0x86 = 0x56 ∨ r 0x86 = 0x57 ∨ r 0x86 = 0x68 ∨ r 0x86 = 0x69) := by
  obtain ⟨_, imp, br, near⟩ := g
  have hy : bgcY (bgcPre r) < 3 := bgcY_lt _
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have ce : sideInput r 0xCE = footApply (bgcPre r) (bgcY (bgcPre r)) 0xCE := sideRam_CE _ _
  have qb : Base (bgcPre r) := fun a ha => by
    rw [o (footing_out a ha).2.2.1 (footing_out a ha).2.2.2]; exact b a ha
  have q6 := (o (i := 0x6D) (by decide) (by decide)).trans p
  have q8 := o (i := 0x86) (by decide) (by decide)
  have qc := o (i := 0xCE) (by decide) (by decide)
  have q9 := o (i := 0x9F) (by decide) (by decide)
  have qe := (o (i := 0x70E) (by decide) (by decide)).trans spring
  have qs := o (i := 0x754) (by decide) (by decide)
  have qd := o (i := 0x714) (by decide) (by decide)
  have fx := foot_place _ _ imp
  have s6 : sideInput r 0x6D = 0x0C := (side_eq _ _ _ place_eb.1).trans ((fx _ (.inl rfl)).trans q6)
  have s8 : sideInput r 0x86 = r 0x86 := (side_eq _ _ _ place_eb.2).trans ((fx _ (.inr rfl)).trans q8)
  have sb : Base (sideInput r) := fun a ha => by
    have w := footing_out a ha
    unfold sideInput bgcSideRam
    rw [w.2.1, Bool.cond_false, footApply_other _ _ w.1]; exact qb a ha
  generalize bgcY (bgcPre r) = y at *
  generalize sideInput r = s at *
  obtain ⟨_, _, _, _, _, _, a7, a8, a9, a10⟩ := adders y hy
  have hw : 6 ≤ s 0x86 &&& 15 ∧ s 0x86 &&& 15 < 10 := by
    unfold window at near; simpa only [Bool.and_eq_true, decide_eq_true_eq] using near
  have side : s 0xCE ≤ 0xA7 ∧ spot (s 0x86) = true := by
    have hk : k = 4 ∨ k = 6 := br.which.imp id (·.1)
    have t := br.pole
    unfold sideTile at t
    rw [eb] at t
    rw [← s8] at x1 x2
    rcases hk with rfl | rfl
    · rw [read sb s6 x1 x2 low br.height.2 (by rw [a7]; decide) (by rw [a8]; decide), a7, a8] at t
      exact side_says _ _ 2 x1 x2 low br.height.2 (.inl rfl) hw t
    · rw [read sb s6 x1 x2 low br.height.2 (by rw [a9]; decide) (by rw [a10]; decide), a9, a10] at t
      exact side_says _ _ 0x0D x1 x2 low br.height.2 (.inr rfl) hw t
  have stay : s 0xCE = bgcPre r 0xCE := by
    rw [foot_CE] at ce
    cases hl : lands cart (bgcPre r) y
    · rw [hl] at ce; exact ce
    · rw [hl, Bool.cond_true] at ce
      have := side.1
      rw [ce] at this low
      exact (landed_row _ low this).elim
  rw [s8, ← q8] at side
  rw [stay] at side low
  have := rises hy qb q6 side.2 low side.1 qe (by rw [qs]; exact size) (by rw [qd, qs]; exact crouch) imp
  rw [q9, q8] at this
  rw [qc] at side
  exact ⟨stay.trans qc, side.1, this⟩

#print axioms low_grab
end Smb.Level.Surface
