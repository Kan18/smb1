import Smb.Level.Surface.MastCollided
import Smb.Level.Surface.PoleOpen

/-!
# The ROM's run of the collision by a pole in any column

`collision_at`: `collision_run` (PoleRun), `open_at`: `Soon.open_run` (PoleOpen): the run from `$B15A` to `$B15D` leaves `collided`. The conditions under which the run is known (`bgcOk`, `GuardOff`) do not change by the move (`ok_slide`, `off_slide`).
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play Smb.Abs
set_option maxRecDepth 12000

variable {d : UInt16} {q r : Ram} {i : UInt16} {P : Nat} {k : UInt8}
variable (w : d &&& (0xF : UInt16) = 0)
include w

theorem sides_slide (h : Fair r) : noSideCoin cart (slide d (sideInput r)) = noSideCoin cart (sideInput r) ∧ noSideClimb cart (slide d (sideInput r)) = noSideClimb cart (sideInput r) ∧
    noSidePipeEntry cart (slide d (sideInput r)) = noSidePipeEntry cart (sideInput r) := by
  have t := side_tiles w h
  have low := side_low h
  generalize sideInput r = s at *
  have kc : slide d s 0xCE = s 0xCE := slide_stays (by decide)
  have k1 : slide d s 0x1D = s 0x1D := slide_stays (by decide)
  have k3 : slide d s 0x33 = s 0x33 := slide_stays (by decide)
  unfold noSideCoin noSideClimb noSidePipeEntry pipeEntry upperProbes lowerProbes
  rw [kc, k1, k3]
  by_cases a : 0x20 ≤ s 0xCE
  · have b : 8 ≤ s 0xCE := (in_rows _ low).2.2.2.2 a
    rw [(t.1 a).1, (t.1 a).2, (t.2 b).1, (t.2 b).2]; simp only [and_self]
  · rw [decide_eq_false a]
    by_cases b : 8 ≤ s 0xCE
    · rw [(t.2 b).1, (t.2 b).2]; simp only [Bool.false_and, Bool.not_false, Bool.true_or, and_self]
    · rw [decide_eq_false b]; simp only [Bool.false_and, Bool.not_false, Bool.true_or, and_self]

/-- **The run is covered or not, wherever the pole is.** -/
theorem ok_slide (h : Fair r) : bgcOk (slide d r) = bgcOk r := by
  obtain ⟨_, _, _, hc, hh⟩ := head_slide w h.posed
  obtain ⟨_, _, im, _, fc, fa, pe, sl⟩ := foot_says w h.posed
  have s := side_slide w h
  have u := sides_slide w h
  unfold sideInput at s u
  rw [pre_slide, box_slide] at s
  unfold bgcOk
  simp only [enter_slide.2, pre_slide, box_slide, s, u.1, u.2.1, u.2.2, hc, hh, fc, fa, pe, sl, im]

/-- A guard at the moved pole is one at the pole. -/
theorem off_slide (f : Fair r) (g : GuardOff (slide d r) k) : GuardOff r k := by
  have s := side_slide w f
  have t := side_tiles w f
  have kc : slide d (sideInput r) 0xCE = sideInput r 0xCE := slide_stays (by decide)
  obtain ⟨_, _, _, hc, hh⟩ := head_slide w f.posed
  obtain ⟨_, _, im, _, fc, fa, pe, sl⟩ := foot_says w f.posed
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, ⟨b1, b2, b3, b4⟩⟩ := g
  rw [pre_slide, box_slide] at g2 g3 g4 g5 g6 g7 g8
  rw [s] at b1 b2 b3 b4 g9
  rw [kc] at b1 b2 b3
  refine ⟨enter_slide.2.symm.trans g1, hc.symm.trans g2, hh.symm.trans g3, fc.symm.trans g4, fa.symm.trans g5, pe.symm.trans g6, sl.symm.trans g7, im.symm.trans g8, ?_, ⟨b1, fun l => by rw [← (t.1 l).1]; exact b2 l, ?_, ?_⟩⟩
  · unfold window at g9 ⊢; rw [← slide_digit (r := sideInput r) w]; exact g9
  · rcases b3 with e | ⟨e, z, u⟩
    · exact .inl e
    · exact .inr ⟨e, by rw [← (t.2 b1.1).1]; exact z, fun l => by rw [← (t.1 l).2]; exact u l⟩
  · rcases b3 with e | ⟨e, _⟩ <;> rw [e] at b4 ⊢
    · rw [(t.2 b1.1).1] at b4; exact b4
    · rw [(t.2 b1.1).2] at b4; exact b4

theorem on_slide (h : Fair r) : onPole (slide d r) = onPole r := by
  have p := probe_slide w h
  unfold onPole
  rw [side_slide w h, pre_slide, box_slide, (foot_says w h.posed).2.2.1, p.1]
  by_cases z : sideHitProbe cart (sideInput r) = 0
  · rw [z]; simp
  · rw [p.2 z]

/-- **`collision_run`**: unless he takes hold of the pole. -/
theorem collision_any (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (h : Ready (slide d s.ram) ∨ Above (slide d s.ram)) (free : ¬ Holds s.ram) : Back s ((CPU.runTo 0xB15D 1210).run s).2 := by
  have f : Fair s.ram := (fair_of h).slide
  cases n : onPole s.ram
  · have n' : onPole (slide d s.ram) = false := (on_slide w f).trans n
    have yes := (h.elim (·.covered n') (·.covered n')).1
    rw [ok_slide w f] at yes
    obtain ⟨a, x, y, p, c, R, e, i, k⟩ := bgc_plain s code pc sp irq yes f.size
    rw [e]
    exact ⟨rfl, rfl, i, ok, rfl, fun j hj => by rw [off_pole n]; exact k j hj⟩
  · have n' : onPole (slide d s.ram) = true := (on_slide w f).trans n
    have wn : window (sideInput (slide d s.ram)) = false := by simpa using fun u => free ((holds_slide w f).1 ⟨n', u⟩)
    obtain ⟨k, g⟩ := h.elim (·.guard n' wn) (·.guard n' wn)
    obtain ⟨⟨b, pr, st, i⟩, q, m⟩ := plain_off s code pc sp irq ok (off_slide w f g) f.size
    refine ⟨q, st, i, b, pr, fun j hj => ?_⟩
    rw [m j hj]; unfold collided; rw [ite_eq_left n]
    exact side_eq _ _ _ (off_outside j hj).2

omit w in
theorem collision_at (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (h : Ready (slide (shift P) s.ram) ∨ Above (slide (shift P) s.ram)) (free : ¬ Holds s.ram) : Back s ((CPU.runTo 0xB15D 1210).run s).2 :=
  collision_any (shift_whole P) s code pc sp irq ok h free

omit w in
theorem word_same {a b a' b' : UInt8} (h : hi (word a b + d) = hi (word a' b' + d)) (l : lo (word a b + d) = lo (word a' b' + d)) : a = a' ∧ b = b' := by
  have e : word a b + d = word a' b' + d := by rw [← word_split (word a b + d), h, l, word_split]
  have e : word a b = word a' b' := by revert e; generalize word a b = u, word a' b' = v; intro e; bv_decide
  revert e; unfold word; intro e; constructor <;> bv_decide
omit w in
/-- The two closed forms are the same if they are when moved. -/
theorem unmoved (h : slide d (collided r) = slide d (bgcApply r)) : collided r = bgcApply r := by
  funext i
  by_cases c : bgcW.contains i = true
  · by_cases st : stays i = true
    · have := congrFun h i
      rwa [slide_stays st, slide_stays st] at this
    · have e6 : i = 0x6D ∨ i = 0x86 := by
        revert c st; unfold stays inside; simp only [bgcW, List.contains_cons, List.contains_nil]; bv_decide
      have a := congrFun h 0x6D
      have b := congrFun h 0x86
      rw [slide_page, slide_page] at a
      rw [slide_x, slide_x] at b
      have k := word_same a b
      rcases e6 with rfl | rfl
      · exact k.1
      · exact k.2
  · have c : bgcW.contains i = false := by simpa using c
    rw [bgcApply_keep _ c]
    unfold collided; split
    · rw [footApply_other _ _ c]
      exact bgcPre_other r (by rintro rfl; exact absurd c (by decide)) (by rintro rfl; exact absurd c (by decide))
    · exact bgcApply_keep _ c

omit w in
/-- **`Soon.open_run`**: from 8 columns to 2 in front of the pole. -/
theorem open_at (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (h : Soon.OpenAt (slide (shift P) s.ram)) : Back s ((CPU.runTo 0xB15D 1210).run s).2 ∧ collided s.ram = bgcApply s.ram := by
  have w := shift_whole P
  have f : Fair s.ram := Fair.slide ⟨h.size, h.crouch, h.dry, y_low _ h.low⟩
  obtain ⟨yes, same⟩ := h.covered
  rw [collided_slide w f, apply_slide w f] at same
  have same := unmoved same
  rw [ok_slide w f] at yes
  obtain ⟨a, x, y, p, c, R, e, i, k⟩ := bgc_plain s code pc sp irq yes f.size
  refine ⟨?_, same⟩
  rw [e]
  exact ⟨rfl, rfl, i, ok, rfl, fun j hj => by rw [same]; exact k j hj⟩

#print axioms collision_at
#print axioms open_at
end Smb.Level.Surface.Mast
