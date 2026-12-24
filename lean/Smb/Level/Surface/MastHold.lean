import Smb.Level.Surface.MastFoot
import Smb.Level.Surface.HangRim

/-!
# He takes hold of a flagpole, in any column

`PoleHold.lean` for a pole in any column: the lemmas of 1-1's pole are used on the state moved there by `slide`, and what they say is carried back.

* `side_slide`, `probe_slide`, `holds_slide`: what his sides find does not change by the move.
* `held_of_guard`: the run from `$B15A` to `$B15D` in which he takes hold, for any map: a grab (`GuardOn`) gives `Held`.
* `hold_any`: the same with the conditions of `PoleHold` asked of the moved state. `place_any`: he is put 7 pixels left of the pole's column looking right, or 7 pixels right of its left edge looking left, if the column is not the
  first one of a page.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Sim.SideClimb.Grab Smb.Level.Surface Smb.Level.Play Smb.Abs
set_option maxRecDepth 12000

variable {d : UInt16} {q r : Ram} {i : UInt16} {y k : UInt8}

/-! ## The prologue and the sides -/

/-- On dry land, not below the screen. -/
structure Fair (r : Ram) : Prop where
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  low : r 0xCE < 0xCF

theorem Fair.slide (h : Fair (slide d r)) : Fair r := by
  obtain ⟨a, b, c, e⟩ := h
  rw [slide_stays (by decide)] at a c e
  rw [slide_stays (by decide), slide_stays (by decide)] at b
  exact ⟨a, b, c, e⟩
theorem Fair.posed (h : Fair r) : Posed (bgcPre r) (bgcY (bgcPre r)) := by
  have o : ∀ {i : UInt16}, i ≠ 0x1D → i ≠ 0x490 → bgcPre r i = r i := fun h1 h2 => bgcPre_other r h1 h2
  refine ⟨by rw [o (by decide) (by decide)]; exact h.size, by rw [o (by decide) (by decide), o (by decide) (by decide)]; exact h.crouch, ?_, by rw [o (by decide) (by decide)]; exact h.low⟩
  unfold bgcY; rw [o (i := 0x704) (by decide) (by decide), h.dry]; rfl

theorem enter_slide : bgcEnter (slide d r) = bgcEnter r ∧ bgcGo (slide d r) = bgcGo r := by
  have a : slide d r 0x716 = r 0x716 := slide_stays (by decide)
  have b : slide d r 0x0E = r 0x0E := slide_stays (by decide)
  have c : slide d r 0xB5 = r 0xB5 := slide_stays (by decide)
  have e : slide d r 0xCE = r 0xCE := slide_stays (by decide)
  simp only [bgcGo, bgcEnter, a, b, c, e, and_self]

theorem pre_slide : bgcPre (slide d r) = slide d (bgcPre r) := by
  funext i
  have o {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : ∀ r, bgcPre r i = r i := fun r => bgcPre_other r h1 h2
  by_cases c : i = 0x1D ∨ i = 0x490
  · have st : stays i = true := by rcases c with rfl | rfl <;> decide
    rw [slide_stays st]
    unfold bgcPre
    rw [enter_slide.1, slide_stays st, slide_stays (i := 0x704) (by decide), slide_stays (i := 0x1D) (by decide), slide_stays (i := 0xB5) (by decide)]
  · rw [not_or] at c
    rw [o c.1 c.2]
    by_cases b : inside i = true
    · have n := back_in (d := d) b
      rw [slide_in b, slide_in b, o (by rintro e; rw [e] at n; exact absurd n (by decide)) (by rintro e; rw [e] at n; exact absurd n (by decide))]
    · have b : inside i = false := by simpa using b
      simp only [slide, b, Bool.cond_false, o c.1 c.2, o (i := 0x6D) (by decide) (by decide), o (i := 0x86) (by decide) (by decide), o (i := 0x71A) (by decide) (by decide), o (i := 0x71B) (by decide) (by decide),
        o (i := 0x71C) (by decide) (by decide), o (i := 0x71D) (by decide) (by decide)]
theorem box_slide : bgcY (slide d q) = bgcY q := by
  unfold bgcY; rw [slide_stays (i := 0x714) (by decide), slide_stays (i := 0x754) (by decide), slide_stays (i := 0x704) (by decide)]

variable (w : d &&& (0xF : UInt16) = 0)
include w

/-- **The state his sides are checked in.** -/
theorem side_slide (h : Fair r) : sideInput (slide d r) = slide d (sideInput r) := by
  have f := foot_slide w h.posed
  unfold sideInput
  rw [pre_slide, box_slide]
  funext i
  by_cases e : i = 0xEB
  · subst e; rw [slide_stays (by decide), sideRam_EB, sideRam_EB]
  · rw [side_eq _ _ _ (beq_false_of_ne e), f]
    by_cases b : inside i = true
    · rw [slide_in b, slide_in b, side_eq _ _ _ (beq_false_of_ne (buffer_out (back_in b)).2)]
    · have b : inside i = false := by simpa using b
      have s {j : UInt16} (n : (j == 0xEB) = false) := side_eq (bgcPre r) (bgcY (bgcPre r)) j n
      simp only [slide, b, Bool.cond_false, s (beq_false_of_ne e), s (j := 0x6D) (by decide), s (j := 0x86) (by decide), s (j := 0x71A) (by decide), s (j := 0x71B) (by decide), s (j := 0x71C) (by decide), s (j := 0x71D) (by decide)]

omit w in
theorem side_low (h : Fair r) : sideInput r 0xCE < 0xCF := by
  have e : sideInput r 0xCE = _ := sideRam_CE _ _
  rw [e, foot_CE, bgcPre_other r (by decide) (by decide)]
  have := h.low
  cases lands cart (bgcPre r) (bgcY (bgcPre r)) <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact this
  · bv_decide

/-- What a side probe that is run finds. -/
theorem side_tiles (h : Fair r) : (0x20 ≤ sideInput r 0xCE → sideTile cart (slide d (sideInput r)) 3 = sideTile cart (sideInput r) 3 ∧ sideTile cart (slide d (sideInput r)) 5 = sideTile cart (sideInput r) 5) ∧
    (8 ≤ sideInput r 0xCE → sideTile cart (slide d (sideInput r)) 4 = sideTile cart (sideInput r) 4 ∧ sideTile cart (slide d (sideInput r)) 6 = sideTile cart (sideInput r) 6) := by
  have box := h.posed.two
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem box))
  have b := in_rows _ (side_low h)
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have go {k dx dy : UInt8} (e : bbXAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dx ∧ bbYAdd cart (bbOffset cart (bgcY (bgcPre r)) + k) = dy) (l : 0x20 ≤ sideInput r 0xCE + dy ∧ sideInput r 0xCE + dy < 0xF0) :
      sideTile cart (slide d (sideInput r)) k = sideTile cart (sideInput r) k := by
    unfold sideTile; rw [slide_stays (i := 0xEB) (by decide), eb]
    exact tile_slide w (by rw [e.2]; exact l.1) (by rw [e.2]; exact l.2)
  refine ⟨fun h20 => ?_, fun h8 => ⟨go ad.2.2.2.2.1 (b.2.1 h8), go ad.2.2.2.2.2.2 (b.2.1 h8)⟩⟩
  have up : 0x20 ≤ sideInput r 0xCE + sideDy (bgcY (bgcPre r)) ∧ sideInput r 0xCE + sideDy (bgcY (bgcPre r)) < 0xF0 := by
    rcases (box_small _ box).2.2.2 with e | e <;> rw [e.2]
    · exact (b.2.2.1 h20).2
    · exact b.2.1 (b.2.2.2.2 h20)
  exact ⟨go ad.2.2.2.1 up, go ad.2.2.2.2.2.1 up⟩

/-- **The probe that ends the side check, and its tile.** -/
theorem probe_slide (h : Fair r) : sideHitProbe cart (slide d (sideInput r)) = sideHitProbe cart (sideInput r) ∧
    (sideHitProbe cart (sideInput r) ≠ 0 → sideTile cart (slide d (sideInput r)) (sideHitProbe cart (sideInput r)) = sideTile cart (sideInput r) (sideHitProbe cart (sideInput r))) := by
  have t := side_tiles w h
  have kc : slide d (sideInput r) 0xCE = sideInput r 0xCE := slide_stays (by decide)
  by_cases l : sideInput r 0xCE < 8
  · have a := probe_top l
    have b := probe_top (s := slide d (sideInput r)) (by rw [kc]; exact l)
    exact ⟨b.trans a.symm, fun n => absurd a n⟩
  have h8 : 8 ≤ sideInput r 0xCE := by revert l; generalize sideInput r 0xCE = v; intro l; bv_decide
  have p := probe_form h8 (side_low h)
  have p' := probe_form (s := slide d (sideInput r)) (by rw [kc]; exact h8) (by rw [kc]; exact side_low h)
  rw [kc, (t.2 h8).1, (t.2 h8).2] at p'
  by_cases u : 0x20 ≤ sideInput r 0xCE
  · rw [(t.1 u).1, (t.1 u).2] at p'
    refine ⟨p'.trans p.symm, fun _ => ?_⟩
    rcases five (decide (0xE4 ≤ sideInput r 0xCE)) (decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 3)) (decide (sideInput r 0xCE < 8) || decide (0xD0 ≤ sideInput r 0xCE))
      (sideTile cart (sideInput r) 4 != 0) (decide (0x20 ≤ sideInput r 0xCE) && upperHit (sideTile cart (sideInput r) 5)) (sideTile cart (sideInput r) 6 != 0) with e | e | e | e | e
    · exact absurd (show sideHitProbe cart (sideInput r) = 0 from e) ‹_›
    all_goals (have e := show sideHitProbe cart (sideInput r) = _ from e; rw [e])
    · exact (t.1 u).1
    · exact (t.2 h8).1
    · exact (t.1 u).2
    · exact (t.2 h8).2
  · rw [decide_eq_false u] at p p'
    simp only [Bool.false_and] at p p'
    refine ⟨p'.trans p.symm, fun n => ?_⟩
    have : sideHitProbe cart (sideInput r) = 4 ∨ sideHitProbe cart (sideInput r) = 6 := by
      cases z4 : sideTile cart (sideInput r) 4 != 0 <;> cases z6 : sideTile cart (sideInput r) 6 != 0 <;> rw [z4, z6] at p
      · exact absurd p n
      · exact .inr p
      · exact .inl p
      · exact .inl p
    rcases this with e | e <;> rw [e]
    · exact (t.2 h8).1
    · exact (t.2 h8).2

/-- **He takes hold of the pole, or not, wherever the pole is.** -/
theorem holds_slide (h : Fair r) : Holds (slide d r) ↔ Holds r := by
  have s := side_slide w h
  have p := probe_slide w h
  have m := (foot_says w h.posed).2.2.1
  have o : onPole (slide d r) = onPole r := by
    unfold onPole
    rw [s, pre_slide, box_slide, m, p.1]
    by_cases z : sideHitProbe cart (sideInput r) = 0
    · rw [z]; simp
    · rw [p.2 z]
  unfold Holds window
  rw [o, s, slide_digit w]

/-! ## The run -/

omit w in
/-- **The collision in which he takes hold of the pole**, for any map (`hold_run`). -/
theorem held_of_guard (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (sz : s.ram 0x754 ≤ 1) (g : GuardOn s.ram (sideHitProbe cart (sideInput s.ram))) : Held s ((CPU.runTo 0xB15D 1210).run s).2 := by
  obtain ⟨⟨b, pr, st, i⟩, q, m⟩ := plain_grab s code pc sp irq ok g sz
  have m : ∀ i, bgcOut i = false → ((CPU.runTo 0xB15D 1210).run s).2.ram i = grabbedOf (selectedCol s.ram) (sideInput s.ram) i := m
  obtain ⟨x8, x6⟩ := side_x g.imp
  have o {i : UInt16} (a : (i == 0xEB) = false) (b : bgcW.contains i = false) (c : i ≠ 0x1D) (d : i ≠ 0x490) : sideInput s.ram i = s.ram i :=
    (side_eq _ _ _ a).trans ((footApply_other _ _ b).trans (bgcPre_other _ c d))
  have sh := grabbed_shape (selectedCol s.ram) (sideInput s.ram)
  rw [x8, x6, o (i := 0x71C) (by decide) (by decide) (by decide) (by decide)] at sh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := grabbed_cells (selectedCol s.ram) (sideInput s.ram)
  rw [o (i := 0x723) (by decide) (by decide) (by decide) (by decide)] at c9
  exact { pc := q, sp := st, irq := i, ok := b, prg := pr, cells := m, routine := (m _ (by decide)).trans c1, state := (m _ (by decide)).trans c2,
          stop := ⟨(m _ (by decide)).trans c3, (m _ (by decide)).trans c4⟩, height := (m _ (by decide)).trans c5, vertical := (m _ (by decide)).trans c6,
          facing := (m _ (by decide)).trans sh.1, x := (m _ (by decide)).trans sh.2.1, page := fun n => (m _ (by decide)).trans (sh.2.2 n),
          saved := (m _ (by decide)).trans c7, score := (m _ (by decide)).trans c8, lock := (m _ (by decide)).trans c9,
          music := ⟨(m _ (by decide)).trans c10, (m _ (by decide)).trans c11⟩,
          kept := fun i a t => by
            obtain ⟨t1, t2, t3, t4, t5⟩ := touched_not t a
            rw [m i a, grabbed_other _ _ t1]; exact o t2 t3 t4 t5 }

omit w in
theorem fair_of (at_ : Ready r ∨ Above r) : Fair r :=
  at_.elim (fun a => ⟨a.size, a.crouch, a.dry, y_low _ a.y2⟩) fun a => ⟨a.size, a.crouch, a.dry, (high_add _ a.y).2.2.2.2.1⟩

/-- **A grab at the moved pole is one at the pole.** -/
theorem guard_slide (at_ : Ready (slide d r) ∨ Above (slide d r)) (h : Holds r) : GuardOn r (sideHitProbe cart (sideInput r)) := by
  have f : Fair r := (fair_of at_).slide
  have s := side_slide w f
  have p := probe_slide w f
  have t := side_tiles w f
  have g := Holds.guard ((holds_slide w f).2 h) at_
  have kc : slide d (sideInput r) 0xCE = sideInput r 0xCE := slide_stays (by decide)
  obtain ⟨_, _, _, hc, hh⟩ := head_slide w f.posed
  obtain ⟨_, _, im, _, fc, fa, pe, sl⟩ := foot_says w f.posed
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨b1, b2, b3, b4⟩⟩ := g
  rw [pre_slide, box_slide] at g2 g3 g4 g5 g6 g7 g8
  rw [s] at b1 b2 b3 b4 g9
  rw [p.1] at b3 b4
  rw [kc] at b1 b2 b3
  refine ⟨enter_slide.2.symm.trans g1, hc.symm.trans g2, hh.symm.trans g3, fc.symm.trans g4, fa.symm.trans g5, pe.symm.trans g6, sl.symm.trans g7, im.symm.trans g8,
    (slide_stays (by decide)).symm.trans g9, h.2, ⟨b1, fun l => by rw [← (t.1 l).1]; exact b2 l, ?_, ?_⟩⟩
  · rcases b3 with e | ⟨e, z, u⟩
    · exact .inl e
    · exact .inr ⟨e, by rw [← (t.2 b1.1).1]; exact z, fun l => by rw [← (t.1 l).2]; exact u l⟩
  · have n : sideHitProbe cart (sideInput r) ≠ 0 := by rcases b3 with e | ⟨e, _⟩ <;> rw [e] <;> decide
    rw [p.2 n] at b4; exact b4

/-- **`hold_run` at any column.** -/
theorem hold_any (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7) (irq : (s.regs.p &&& 4 == 0) = false)
    (ok : s.bad = false) (at_ : Ready (slide d s.ram) ∨ Above (slide d s.ram)) (h : Holds s.ram) : Held s ((CPU.runTo 0xB15D 1210).run s).2 :=
  held_of_guard s code pc sp irq ok (fair_of at_).slide.size (guard_slide w at_ h)

#print axioms hold_any
end Smb.Level.Surface.Mast
