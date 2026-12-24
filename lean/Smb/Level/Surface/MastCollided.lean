import Smb.Level.Surface.MastPlace

/-!
# The whole collision commutes with the move

`collided_slide`: `collided (slide d r) = slide d (collided r)`. So a theorem about `collided r` at 1-1's pole, asked of the moved state, is one about the state itself, moved back (`foot_of_slide`). `collides_at`: `collides` by a pole in any column, as a sample.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play
open Smb.Bound.Opening33 (X stopped readX)
set_option maxRecDepth 12000

variable {d : UInt16} {q r : Ram} {i : UInt16} {P : Nat}

/-- A push writes no cell but these. -/
theorem impede_out (side : UInt8) (q : Ram) (h : i ≠ 0x490 ∧ i ≠ 0x57 ∧ i ≠ 0x785 ∧ i ≠ 0x86 ∧ i ≠ 0x6D ∧ i ≠ 0) : impedeRam side q i = q i := by
  obtain ⟨a, b, c, e, f, g⟩ := h
  unfold impedeRam
  simp only [beq_false_of_ne a, beq_false_of_ne b, beq_false_of_ne c, beq_false_of_ne e, beq_false_of_ne f, beq_false_of_ne g, Bool.cond_false, Bool.cond_self]
/-- Two states that agree where `slide` looks, moved. -/
theorem slide_congr {q' : Ram} (h : ∀ j ∈ ([0x6D, 0x86, 0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), q j = q' j) (k : inside i = true → q (back d i) = q' (back d i)) (st : stays i = true → q i = q' i) :
    slide d q i = slide d q' i := by
  by_cases b : inside i = true
  · rw [slide_in b, slide_in b]; exact k b
  by_cases s : stays i = true
  · rw [slide_stays s, slide_stays s]; exact st s
  have b : inside i = false := by simpa using b
  unfold slide
  rw [h 0x6D (by decide), h 0x86 (by decide), h 0x71A (by decide), h 0x71B (by decide), h 0x71C (by decide), h 0x71D (by decide), b]
  by_cases a1 : i = 0x6D
  · rw [a1]; rfl
  by_cases a2 : i = 0x86
  · rw [a2]; rfl
  have e : stays i = false := by simpa using s
  unfold stays at e
  simp only [beq_false_of_ne a1, beq_false_of_ne a2, b, Bool.or_false, Bool.false_or, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at e
  rcases e with ((e | e) | e) | e <;> rw [e] <;> rfl

theorem impede_slide (side : UInt8) : impedeRam side (slide d q) = slide d (impedeRam side q) := by
  funext i
  by_cases st : stays i = true
  · rw [impede_rest side st, slide_stays st]
  have far {j : UInt16} (h : (j = 0x71A ∨ j = 0x71B ∨ j = 0x71C ∨ j = 0x71D) ∨ inside j = true) : j ≠ 0x490 ∧ j ≠ 0x57 ∧ j ≠ 0x785 ∧ j ≠ 0x86 ∧ j ≠ 0x6D ∧ j ≠ 0 := by
    revert h; unfold inside; intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro e; subst e; revert h; decide)
  by_cases a1 : i = 0x6D
  · rw [a1]; exact (impede_moved side).1
  by_cases a2 : i = 0x86
  · rw [a2]; exact (impede_moved side).2
  have h : (i = 0x71A ∨ i = 0x71B ∨ i = 0x71C ∨ i = 0x71D) ∨ inside i = true := by
    have e : stays i = false := by simpa using st
    unfold stays at e
    simp only [beq_false_of_ne a1, beq_false_of_ne a2, Bool.false_or, Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at e
    rcases e with (((e | e) | e) | e) | e
    · exact .inl (.inl e)
    · exact .inl (.inr (.inr (.inl e)))
    · exact .inl (.inr (.inl e))
    · exact .inl (.inr (.inr (.inr e)))
    · exact .inr e
  rw [impede_out _ _ (far h)]
  rcases h with (rfl | rfl | rfl | rfl) | b
  · rw [slide_1a, slide_1a, impede_out _ _ (far (.inl (by simp))), impede_out _ _ (far (.inl (by simp)))]
  · rw [slide_1b, slide_1b, impede_out _ _ (far (.inl (by simp))), impede_out _ _ (far (.inl (by simp)))]
  · rw [slide_left, slide_left, impede_out _ _ (far (.inl (by simp))), impede_out _ _ (far (.inl (by simp)))]
  · rw [slide_1d, slide_1d, impede_out _ _ (far (.inl (by simp))), impede_out _ _ (far (.inl (by simp)))]
  · rw [slide_in b, slide_in b, impede_out _ _ (far (.inr (back_in b)))]

variable (w : d &&& (0xF : UInt16) = 0)
include w

theorem raw_slide (h : Fair r) : bgcRaw (slide d r) = slide d (bgcRaw r) := by
  have m := (foot_says w h.posed).2.2.1
  have f := foot_slide w h.posed
  have p := probe_slide w h
  have s := side_slide w h
  have b : sideBlocks cart (sideInput (slide d r)) = sideBlocks cart (sideInput r) ∧ sideOf cart (sideInput (slide d r)) = sideOf cart (sideInput r) := by
    rw [s]; unfold sideBlocks sideOf blocksSide springBusy
    rw [p.1, slide_stays (i := 0x70E) (by decide)]
    refine ⟨?_, rfl⟩
    by_cases z : sideHitProbe cart (sideInput r) = 0
    · rw [z]; simp
    · rw [p.2 z]
  unfold sideInput at b
  rw [pre_slide, box_slide] at b
  unfold bgcRaw
  simp only [pre_slide, box_slide, enter_slide.2, m, f, b.1, b.2, impede_slide]
  generalize impeded cart (bgcPre r) (bgcY (bgcPre r)) = t
  generalize sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r))) = u
  cases bgcGo r <;> cases t <;> cases u <;> simp only [Bool.not_true, Bool.not_false, Bool.cond_true, Bool.cond_false]

theorem apply_slide (h : Fair r) : bgcApply (slide d r) = slide d (bgcApply r) := by
  funext i
  by_cases c : bgcW.contains i = true
  · have e : bgcApply (slide d r) i = bgcRaw (slide d r) i := by unfold bgcApply; rw [c]; rfl
    rw [e, raw_slide w h]
    have k {j : UInt16} (hj : bgcW.contains j = true) : bgcRaw r j = bgcApply r j := by unfold bgcApply; rw [hj]; rfl
    have k' {j : UInt16} (hj : bgcW.contains j = true ∨ j ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16)) (g : bgcRaw r j = r j ∨ bgcW.contains j = true) : bgcRaw r j = bgcApply r j := by
      rcases g with g | g
      · by_cases t : bgcW.contains j = true
        · exact k t
        · rw [g, bgcApply_keep _ (by simpa using t)]
      · exact k g
    have n : inside i = false := by
      cases t : inside i
      · rfl
      · exact absurd c (by rw [(buffer_out t).1]; decide)
    by_cases st : stays i = true
    · rw [slide_stays st, slide_stays st, k c]
    · have e6 : i = 0x6D ∨ i = 0x86 := by
        revert c st; unfold stays inside; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
      rcases e6 with rfl | rfl
      · rw [slide_page, slide_page, k (by decide), k (by decide)]
      · rw [slide_x, slide_x, k (by decide), k (by decide)]
  · have c : bgcW.contains i = false := by simpa using c
    rw [bgcApply_keep _ c]
    by_cases b : inside i = true
    · rw [slide_in b, slide_in b, bgcApply_keep _ (buffer_out (back_in b)).1]
    by_cases st : stays i = true
    · rw [slide_stays st, slide_stays st, bgcApply_keep _ c]
    have k (j : UInt16) (hj : j ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16)) : bgcApply r j = r j := bgcApply_keep _ (by revert j; decide)
    have e : (i = 0x71A ∨ i = 0x71C) ∨ i = 0x71B ∨ i = 0x71D := by
      revert c st b; unfold stays inside; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
    rcases e with (rfl | rfl) | rfl | rfl
    · rw [slide_1a, slide_1a, k _ (by decide), k _ (by decide)]
    · rw [slide_left, slide_left, k _ (by decide), k _ (by decide)]
    · rw [slide_1b, slide_1b, k _ (by decide), k _ (by decide)]
    · rw [slide_1d, slide_1d, k _ (by decide), k _ (by decide)]

/-- **The collision by a pole in any column is the one by 1-1's pole, moved.** -/
theorem collided_slide (h : Fair r) : collided (slide d r) = slide d (collided r) := by
  have o : onPole (slide d r) = onPole r := by
    have s := side_slide w h
    have p := probe_slide w h
    unfold onPole
    rw [s, pre_slide, box_slide, (foot_says w h.posed).2.2.1, p.1]
    by_cases z : sideHitProbe cart (sideInput r) = 0
    · rw [z]; simp
    · rw [p.2 z]
  unfold collided
  rw [o, pre_slide, box_slide, foot_slide w h.posed, apply_slide w h]
  split <;> rfl

omit w in
/-- The abstract state of the paths, moved. -/
theorem foot_of_slide (q : Ram) : footOf (slide d q) = { footOf q with p := placeR (slide d q) } := by
  unfold footOf airOf readX
  simp only [slide_stays (d := d) (r := q) (i := 0x1D) (by decide), slide_stays (d := d) (r := q) (i := 0xCE) (by decide), slide_stays (d := d) (r := q) (i := 0x416) (by decide), slide_stays (d := d) (r := q) (i := 0x9F) (by decide),
    slide_stays (d := d) (r := q) (i := 0x433) (by decide), slide_stays (d := d) (r := q) (i := 0x709) (by decide), slide_stays (d := d) (r := q) (i := 0x70A) (by decide), slide_stays (d := d) (r := q) (i := 0x57) (by decide),
    slide_stays (d := d) (r := q) (i := 0x705) (by decide), slide_stays (d := d) (r := q) (i := 0x33) (by decide), slide_stays (d := d) (r := q) (i := 0x45) (by decide), slide_stays (d := d) (r := q) (i := 0x700) (by decide),
    slide_stays (d := d) (r := q) (i := 0x703) (by decide)]

omit w in
/-- **`collides` by a pole in column `P`**: what the collision does at the pole's foot, with his place counted from the pole as if it stood in column 198. -/
theorem collides_at (h : Ready (slide (shift P) r)) {y : X} (hx : readX r = stopped y y.v) (c : Foot) :
    let f := { footOf (collided r) with p := placeR (slide (shift P) (collided r)) }
    Lands y (placeR (slide (shift P) r)) (airOf r) f ∧ Falls c (airOf r) f ∧ Topped f := by
  intro f
  have a := collided_slide (shift_whole P) (fair_of (.inl h)).slide
  have e := foot_of_slide (d := shift P) r
  have ex : readX (slide (shift P) r) = readX r := congrArg Foot.x e
  have ea : airOf (slide (shift P) r) = airOf r := congrArg Foot.air e
  have k := collides h (ex.trans hx) c
  rw [a, ea, foot_of_slide] at k
  exact k

#print axioms collided_slide
#print axioms collides_at
end Smb.Level.Surface.Mast
