import Smb.Level.Surface.MastSlide

/-!
# The check of head and feet commutes with the move

`foot_slide`: `footApply` behind `slide` is `slide` behind `footApply`, the push out of a wall across a page border included.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface
set_option maxRecDepth 12000

variable {d : UInt16} {q r : Ram} {i : UInt16} {y : UInt8} (w : d &&& (0xF : UInt16) = 0)
include w

omit w in
theorem impede_place (side : UInt8) (q : Ram) : impedeRam side q 0x6D = bif impedeInto side q then hi (word (q 0x6D) (q 0x86) + (bif side == 1 then 0xFFFF else 1)) else q 0x6D := by
  unfold impedeRam
  simp only [show ((0x6D : UInt16) == 0x490) = false by decide, show ((0x6D : UInt16) == 0x57) = false by decide, show ((0x6D : UInt16) == 0x785) = false by decide, show ((0x6D : UInt16) == 0x86) = false by decide,
    show ((0x6D : UInt16) == 0x6D) = true by decide, Bool.cond_false, Bool.cond_true, hi, word]
omit w in
theorem impede_x (side : UInt8) (q : Ram) : impedeRam side q 0x86 = bif impedeInto side q then lo (word (q 0x6D) (q 0x86) + (bif side == 1 then 0xFFFF else 1)) else q 0x86 := by
  unfold impedeRam
  simp only [show ((0x86 : UInt16) == 0x490) = false by decide, show ((0x86 : UInt16) == 0x57) = false by decide, show ((0x86 : UInt16) == 0x785) = false by decide, show ((0x86 : UInt16) == 0x86) = true by decide,
    Bool.cond_false, Bool.cond_true, lo, word]
omit w in
theorem into_slide (side : UInt8) : impedeInto side (slide d q) = impedeInto side q := by unfold impedeInto; rw [slide_stays (i := 0x57) (by decide)]
omit w in
theorem word_split (v : UInt16) : word (hi v) (lo v) = v := by unfold word hi lo; bv_decide
omit w in
theorem word_eq {a b : UInt8} {v : UInt16} (h : a = hi v) (k : b = lo v) : word a b = v := by rw [h, k, word_split]

omit w in
/-- **A push out of a wall, moved**: his place. -/
theorem impede_moved (side : UInt8) : impedeRam side (slide d q) 0x6D = slide d (impedeRam side q) 0x6D ∧ impedeRam side (slide d q) 0x86 = slide d (impedeRam side q) 0x86 := by
  rw [slide_page, slide_x, impede_place, impede_x, impede_place, impede_x, into_slide, slide_page, slide_x]
  cases impedeInto side q
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.cond_true, word_split]
    generalize word (q 0x6D) (q 0x86) = a; generalize (bif side == 1 then (0xFFFF : UInt16) else 1) = b
    have e : a + d + b = a + b + d := by bv_decide
    rw [e]; exact ⟨rfl, rfl⟩
omit w in
/-- And the other cells. -/
theorem impede_rest (side : UInt8) (h : stays i = true) : impedeRam side (slide d q) i = impedeRam side q i := by
  have n : (i == 0x6D) = false ∧ (i == 0x86) = false := by
    unfold stays at h; simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h; exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2⟩
  unfold impedeRam
  rw [into_slide]
  simp only [n.1, n.2, Bool.cond_false, slide_stays h, slide_stays (d := d) (r := q) (i := 0x490) (by decide)]

omit w in
theorem foot_page (q : Ram) (y : UInt8) : footApply q y 0x6D = (bif impeded cart q y then impedeRam (q 0x45) q 0x6D else q 0x6D) ∧ footApply q y 0x86 = (bif impeded cart q y then impedeRam (q 0x45) q 0x86 else q 0x86) := by
  unfold footApply
  simp only [show ((0x6D : UInt16) == 0x1D) = false by decide, show ((0x6D : UInt16) == 0xCE) = false by decide, show ((0x6D : UInt16) == 0x9F) = false by decide, show ((0x6D : UInt16) == 0x433) = false by decide,
    show ((0x6D : UInt16) == 0x484) = false by decide, show ((0x6D : UInt16) == 0x6D) = true by decide, show ((0x86 : UInt16) == 0x1D) = false by decide, show ((0x86 : UInt16) == 0xCE) = false by decide,
    show ((0x86 : UInt16) == 0x9F) = false by decide, show ((0x86 : UInt16) == 0x433) = false by decide, show ((0x86 : UInt16) == 0x484) = false by decide, show ((0x86 : UInt16) == 0x86) = true by decide,
    Bool.or_self, Bool.or_true, Bool.true_or, Bool.true_and, Bool.cond_false, and_self]

omit w in
theorem slide_1a : slide d r 0x71A = hi (word (r 0x71A) (r 0x71C) + d) := rfl
omit w in
theorem slide_1b : slide d r 0x71B = hi (word (r 0x71B) (r 0x71D) + d) := rfl
omit w in
theorem slide_1d : slide d r 0x71D = lo (word (r 0x71B) (r 0x71D) + d) := rfl
omit w in
theorem buffer_out (h : inside i = true) : bgcW.contains i = false ∧ i ≠ 0xEB := by
  revert h; unfold inside; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide

/-- **The check of head and feet commutes with the move.** -/
theorem foot_slide (h : Posed q y) : footApply (slide d q) y = slide d (footApply q y) := by
  funext i
  obtain ⟨_, l, m, sp, _⟩ := foot_says w h
  have hs := (head_slide w h).2.2.1
  by_cases b : inside i = true
  · rw [slide_in b, footApply_other _ _ (buffer_out b).1, slide_in b, footApply_other _ _ (buffer_out (back_in b)).1]
  by_cases st : stays i = true
  · have im := impede_rest (d := d) (q := q) (q 0x45) st
    rw [slide_stays st]
    unfold footApply
    simp only [l, m, sp, hs, im, slide_stays st, slide_stays (d := d) (r := q) (i := 0x1D) (by decide), slide_stays (d := d) (r := q) (i := 0xCE) (by decide), slide_stays (d := d) (r := q) (i := 0x45) (by decide)]
  have pq := foot_page q y
  have ps := foot_page (slide d q) y
  rw [m, slide_stays (i := 0x45) (by decide)] at ps
  have mv := impede_moved (d := d) (q := q) (q 0x45)
  have edge (j : UInt16) (hj : j ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16)) : footApply q y j = q j ∧ footApply (slide d q) y j = slide d q j :=
    ⟨footApply_other _ _ (by revert j; decide), footApply_other _ _ (by revert j; decide)⟩
  have s : stays i = false := by simpa using st
  unfold stays at s
  simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at s
  rcases s with ((((((s | s) | s) | s) | s) | s) | s)
  · subst s; rw [ps.1, slide_page (r := footApply q y), pq.1, pq.2]
    cases impeded cart q y
    · rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, slide_page]
    · rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mv.1, slide_page]
  · subst s; rw [ps.2, slide_x (r := footApply q y), pq.1, pq.2]
    cases impeded cart q y
    · rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, slide_x]
    · rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mv.2, slide_x]
  · subst s; rw [(edge _ (by decide)).2, slide_1a, slide_1a, (edge 0x71A (by decide)).1, (edge 0x71C (by decide)).1]
  · subst s; rw [(edge _ (by decide)).2, slide_left, slide_left, (edge 0x71A (by decide)).1, (edge 0x71C (by decide)).1]
  · subst s; rw [(edge _ (by decide)).2, slide_1b, slide_1b, (edge 0x71B (by decide)).1, (edge 0x71D (by decide)).1]
  · subst s; rw [(edge _ (by decide)).2, slide_1d, slide_1d, (edge 0x71B (by decide)).1, (edge 0x71D (by decide)).1]
  · exact absurd s b

#print axioms foot_slide
end Smb.Level.Surface.Mast
