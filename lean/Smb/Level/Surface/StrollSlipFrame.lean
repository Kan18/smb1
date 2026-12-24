import Smb.Level.Surface.StrollSlipJoint
import Smb.Level.Surface.StrollSlipHead
import Smb.Level.Surface.StrollSlipTail

/-!
# One frame of the slide (`$0E` = 4) with the screen's left edge from `$B67` to `$C49`

`slip_frame`: as `slide_frame`, for more screens and any size, and it keeps the tiles of `farSky`. `slip_next`: with the clock and the digits.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Bound.Sweep (Aligned)
open Map (Known)

variable {r e s x y : Ram}

/-- Between two frames of the slide, but for `$0E` and `$723`. -/
structure Slipping (r : Ram) : Prop where
  on : Slips r
  slot : Known flagSlot r
  flag : 0x30 ≤ r 0xD4 ∧ r 0xD4 ≤ 0xAB
  calm : Known calm r

/-- The cells of `Slips` besides the world and the map. -/
def slipOwn : List UInt16 := [0x1D, 0x33, 0x57, 0x705, 0x6D, 0x86, 0xB5, 0x490, 0x70B, 0xCE, 0x71A, 0x71B, 0x71C, 0x71D]

/-! ## Which part touches what -/

theorem slip_sky : ∀ a ∈ skyAt, a ∈ slipHead.held ∧ a ∈ slipTail.held ∧ a < 0x800 ∧ inRanges clockRanges a = false ∧ inRanges slideRanges a = false ∧ inRanges flagRanges a = false ∧
    inRanges loadRanges a = false := by
  have h : (skyAt.all fun a => slipHead.held.contains a && slipTail.held.contains a && decide (a < 0x800) && !inRanges clockRanges a && !inRanges slideRanges a && !inRanges flagRanges a &&
    !inRanges loadRanges a) = true := by native_decide
  intro a ha; simpa [and_assoc] using List.all_eq_true.1 h a ha
theorem slip_scene : ∀ a ∈ sceneCells, a ≠ 0x77F ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a < 0x800 ∧ inRanges slideRanges a = false := by
  have h : (sceneCells.all fun a => a != 0x77F && a != 0x783 && a != 0x789 && decide (a < 0x800) && !inRanges slideRanges a) = true := by native_decide
  intro a ha; simpa [and_assoc] using List.all_eq_true.1 h a ha
theorem slip_own : ∀ a ∈ slipOwn, a ∈ gripCellsAt ∧ a ≠ 0x77F ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a ≠ 0xD4 ∧ a ≠ 0x0E := by decide

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap counts locks heights slideRanges flagRanges loadRanges clockRanges clearSky skyAt farAt

theorem slip_down (d : Down slipHead r x) : Down slidHead r x := by
  have m {a : UInt16} (h : a ∈ slidHead.held) : a ∈ slipHead.held := List.mem_append_right _ h
  exact ⟨fun h => d.phase (m h), fun h => d.t783 (m h), fun h => d.t789 (m h), fun a h => d.same a (m h)⟩

theorem broad_same {sc : Cells} (hs : sc ∈ slipScreens) (k : ∀ a ∈ slipOwn, e a = r a) (h : Known sc r) : Known sc e := fun d hd => by
  have : d.1 ∈ slipOwn := by
    simp only [slipScreens, rimScreen, broad, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
  rw [k _ this]; exact h d hd

theorem Slips.same (h : Slips r) (k : ∀ a ∈ slipOwn, e a = r a) (w : ∀ a ∈ sceneCells, e a = r a) (m : ∀ a ∈ skyAt, e a = r a) : Slips e := by
  obtain ⟨sc, hs, q⟩ := h.screen
  refine ⟨fun d hd => ?_, by rw [k _ (by decide)]; exact h.height, ⟨sc, hs, broad_same hs k q⟩, h.world.same w (k _ (by decide)), fun d hd => by rw [m _ (sky_in d hd)]; exact h.sky d hd⟩
  have : e d.1 = r d.1 := by
    simp only [slipHis, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact w _ area_in | (exact k _ (by decide))
  rw [this]; exact h.body d hd

/-- Behind his routine. -/
theorem Slips.step (h : Slips x) (st : SlipStep x y) : Slips y := by
  have p {a : UInt16} {v : UInt8} (m : (a, VS.set [v]) ∈ slipPost (x 0x723)) : y a = v := one_of st.post m
  have o {a : UInt16} (l : a < 0x800) (n : inRanges slideRanges a = false) : y a = x a := st.same a l n
  have b {a : UInt16} {v : VS} (hd : (a, v) ∈ slipHis) : v.mem (x a) = true := h.body _ hd
  have y86 : y 0x86 = 0x59 := p (by simp [slipPost])
  have x86 : x 0x86 = 0x59 := one_of h.body (by simp [slipHis])
  obtain ⟨sc, hs, q⟩ := h.screen
  refine ⟨fun d hd => ?_, downTo_low _ h.height _ st.height, ⟨sc, hs, fun d hd => ?_⟩,
    h.world.near (fun a ha => o (slip_scene a ha).2.2.2.1 (slip_scene a ha).2.2.2.2) (by rw [x86]; decide) (by rw [y86]; decide),
    fun d hd => by have c := slip_sky _ (sky_in d hd); rw [o c.2.2.1 c.2.2.2.2.1]; exact h.sky d hd⟩
  · simp only [slipHis, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem (p (by simp [slipPost]))
    · exact one_mem (p (by simp [slipPost]))
    · exact one_mem (p (by simp [slipPost]))
    · exact one_mem (p (by simp [slipPost]))
    · exact one_mem (p (by simp [slipPost]))
    · exact one_mem y86
    · exact one_mem (p (by simp [slipPost]))
    · dsimp only; rw [p (a := 0x490) (v := 0xFF) (by simp [slipPost])]; decide
    · dsimp only; rw [o (by decide) (by unfold slideRanges; decide)]; exact b (by simp [slipHis])
    · dsimp only; rw [o (by decide) (by unfold slideRanges; decide)]; exact b (by simp [slipHis])
  · have : d.1 ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16) := by
      simp only [slipScreens, rimScreen, broad, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp)
    have c : ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), a < 0x800 ∧ inRanges slideRanges a = false := by unfold slideRanges; decide
    rw [o (c _ this).1 (c _ this).2]; exact q d hd

/-! ## The second half -/

def slipEnd : List (Station last) := [(.must, flagJoint flag_table, slipTail), (.must, countJ, slipTail)]

theorem slip_keeps (w : World r) (t : Trip true true slipTail (effs2 slipEnd) r e) :
    World e ∧ Flagged r e ∧ (∀ a ∈ slidHis, a ≠ 0xD4 → a ≠ 0x0E → e a = r a) ∧ ∀ a ∈ skyAt, e a = r a := by
  have weak {a b : Ram} (h : slipTail.Still a b) : slidTail.Still a b := ⟨fun i hi => h.1 i (List.mem_append_right _ hi), h.2⟩
  obtain ⟨a, b, s1, f, t⟩ := t.must
  obtain ⟨u, v, s2, j, t⟩ := t.must
  have s3 : slipTail.Still v e := t.2
  have k := slid_keeps w (show Trip true true slidTail (effs2 slidEnd) r e from .inr (.inr ⟨a, b, weak s1, f, .inr (.inr ⟨u, v, weak s2, j, ⟨rfl, weak s3⟩⟩)⟩))
  refine ⟨k.1, k.2.1, k.2.2.1, fun i hi => ?_⟩
  obtain ⟨_, c2, c3, _, _, c6, c7⟩ := slip_sky i hi
  have f : FlagStep a b := f
  have j : MapStep u v := j
  exact (s3.1 i c2).trans ((j.same i c3 c7).trans ((s2.1 i c2).trans ((f.same i c3 c6).trans (s1.1 i c2))))

theorem slip_needs (w : World r) (h : 0x30 ≤ r 0xD4 ∧ r 0xD4 ≤ 0xAB) : Needs2 slipTail slipEnd r := by
  have weak {a b : Ram} (h : slipTail.Still a b) : slidTail.Still a b := ⟨fun i hi => h.1 i (List.mem_append_right _ hi), h.2⟩
  refine ⟨fun e => (by cases e), fun a s1 => ⟨?_, fun b f => ⟨fun e => (by cases e), fun u s2 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
  · show 0x30 ≤ a 0xD4 ∧ a 0xD4 ≤ 0xAB
    rw [(weak s1).1 0xD4 (tail_in (.inl (slot_slid (by decide))))]; exact h
  · have f : FlagStep a b := f
    exact (((w.held (weak s1)).flagged f).held (weak s2)).count

/-! ## The frame -/

theorem slip_kinds (b : UInt8) (hb : b = 4 ∨ b = 0) :
    last.Kinds slipWatch (stSlip (pressed b)) (0xAEF6, lastSlip) slipHead (threeOf slipHead (slipJoint b)) slipTail slipEnd where
  start := slip_start
  gate := ⟨_, slip_gate⟩
  head := by
    rcases hb with rfl | rfl
    · exact ⟨_, slip_head4⟩
    · exact ⟨_, slip_head0⟩
  tail := ⟨_, slip_tail⟩
  within := by
    have : ∀ b ∈ ([4, 0] : List UInt8), (slipHead.cells ++ (stSlip (pressed b)).map (·.1)).all slipWatch.contains = true := List.all_eq_true.1 slip_within
    exact this b (by rcases hb with rfl | rfl <;> decide)
  ext := Area.routine last_loader
  low := last_low

/-- In front of his routine. -/
theorem Slips.down (h : Slips r) (d : Down slipHead r x) : Slips x := by
  have d' := slip_down d
  exact h.same (fun a ha => by obtain ⟨c1, c2, c3, c4, _⟩ := slip_own a ha; exact down_same d' (.inl (his_slid c1)) c2 c3 c4)
    (fun a ha => by obtain ⟨c1, c2, c3, _⟩ := slip_scene a ha; exact down_same d' (.inr ha) c1 c2 c3)
    fun a ha => by obtain ⟨c1, _, c3, c4, _⟩ := slip_sky a ha; exact d.same a c1 c3 c4

theorem Slipping.start (h : Slipping r) (h4 : r 0x0E = 4) (coins : Known slotCells r) {b : UInt8} (hb : button (r 0xCE) = b) :
    ∀ d ∈ stSlip (pressed b), d.2.mem (r d.1) = true := by
  intro d hd
  have sky (d) (hd : d ∈ highRows ++ farSky) : d.2.mem (r d.1) = true := h.on.sky d (by unfold clearSky; exact hd)
  rcases List.mem_append.1 hd with hd | hd
  · unfold stSlid slidMap at hd
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | (((hd | hd) | hd) | hd) | hd | hd
    · exact one_mem h4
    · exact coins d hd
    · rcases hd with rfl | hd
      · show (VS.set (pressed b)).mem (r 0xCE) = true
        have : r 0xCE ∈ pressed b := List.mem_filter.2 ⟨h.on.height, by simpa using hb⟩
        simpa [VS.mem] using this
      · exact h.calm d (by simpa using hd)
    · exact h.slot d hd
    · exact h.on.world.idle d hd
    · exact h.on.world.way d hd
    · exact sky d (List.mem_append_left _ hd)
  · exact sky d (List.mem_append_right _ hd)

/-- **One frame of the slide.** -/
theorem slip_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h4 : c.p.ram 0x0E = 4) (h : Slipping c.p.ram) (l : c.p.ram 0x723 ∈ counts) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ Entry (fun r => last.Between r ∧ Slipping r ∧ (∀ a ∈ slidRest, r a = c.p.ram a) ∧ (SlideHeld c.p.ram r ∨ SlideMoved c.p.ram r)) c' := by
  have went {s : Ram} (t : Trip false true slipHead (effs2 (threeOf slipHead (slipJoint (button (c.p.ram 0xCE))))) c.p.ram s) :
      Slips s ∧ (∀ a ∈ slidRest, s a = c.p.ram a) ∧ s 0xD4 = c.p.ram 0xD4 ∧ s 0x77F = phaseTick (c.p.ram 0x77F) ∧ s 0xCE ∈ downTo (c.p.ram 0xCE) ∧
        s 0x723 = c.p.ram 0x723 + 1 ∧ s 0x783 = lower (c.p.ram 0x783) ∧ s 0x789 = 0 := by
    obtain ⟨x, y, d0, eff, st⟩ := three_through t
    have st1 : SlipStep x y := eff
    have ox := h.on.down d0
    have oy := ox.step st1
    have d := slip_down d0
    have lx : x 0x723 = c.p.ram 0x723 := down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)
    have cx : x 0xCE = c.p.ram 0xCE := down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)
    have k {a : UInt16} (m : a ∈ slidHis ∨ a ∈ sceneCells) : s a = y a := st.1 a (List.mem_append_right _ (head_in m))
    have g {a : UInt16} (m : a ∈ gripCellsAt) : s a = y a := k (.inl (his_slid m))
    refine ⟨oy.same (fun a ha => g (slip_own a ha).1) (fun a ha => k (.inr ha)) (fun a ha => st.1 a (slip_sky a ha).1), fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨m1, _, _, n3, n4, n5, lt, _⟩ := rest (.inl ha)
      have c : ∀ a ∈ slidRest, inRanges slideRanges a = false := by unfold slideRanges; decide
      rw [k (.inl m1), st1.same a lt (c a ha)]; exact down_same d (.inl m1) n3 n4 n5
    · rw [k (.inl (slot_slid (by decide))), st1.same 0xD4 (by decide) (by unfold slideRanges; decide)]
      exact down_same d (.inl (slot_slid (by decide))) (by decide) (by decide) (by decide)
    · rw [k (.inl phase_slid), st1.same 0x77F (by decide) (by unfold slideRanges; decide)]; exact d.phase (head_in (.inl phase_slid))
    · rw [g (by decide), ← cx]; exact st1.height
    · rw [g (by decide), one_of st1.post (a := 0x723) (v := x 0x723 + 1) (by simp [slipPost]), lx]
    · rw [g (by decide), st1.same 0x783 (by decide) (by unfold slideRanges; decide)]; exact d.t783 (head_in (.inl (his_slid (by decide))))
    · rw [g (by decide)]; exact one_of st1.post (by simp [slipPost])
  have x := (slip_kinds _ (button_of (c.p.ram 0xCE))).route he (h.start h4 coins rfl)
    (three_needs fun x d => ⟨h.on.down d, by rw [down_same (slip_down d) (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)]; exact l,
      by rw [down_same (slip_down d) (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)]⟩)
    fun _ _ _ t => slip_needs (went t).1.world (by rw [(went t).2.2.1]; exact h.flag)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have slot {e : Ram} (k : ∀ a ∈ slidRest, e a = c.p.ram a) : Known flagSlot e ∧ Known calm e := by
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · have : d.1 ∈ slidRest := by
        simp only [flagSlot, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> (dsimp only; decide)
      rw [k _ this]; exact h.slot d hd
    · have : d.1 ∈ slidRest := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> (dsimp only; decide)
      rw [k _ this]; exact h.calm d hd
  have all : Slipping c'.p.ram ∧ (∀ a ∈ slidRest, c'.p.ram a = c.p.ram a) ∧ (SlideHeld c.p.ram c'.p.ram ∨ SlideMoved c.p.ram c'.p.ram) := by
    rcases e.ram.2 with t | ⟨s1, _, t, t'⟩
    · have st := three_halt t
      have k {a : UInt16} (m : a ∈ slidHis ∨ a ∈ sceneCells) : c'.p.ram a = c.p.ram a := st.1 a (List.mem_append_right _ (head_in m))
      have g {a : UInt16} (m : a ∈ gripCellsAt) : c'.p.ram a = c.p.ram a := k (.inl (his_slid m))
      have stay : ∀ a ∈ slidRest, c'.p.ram a = c.p.ram a := fun a ha => k (.inl (rest (.inl ha)).1)
      have d4 : c'.p.ram 0xD4 = c.p.ram 0xD4 := k (.inl (slot_slid (by decide)))
      exact ⟨⟨h.on.same (fun a ha => g (slip_own a ha).1) (fun a ha => k (.inr ha)) (fun a ha => st.1 a (slip_sky a ha).1), (slot stay).1, by rw [d4]; exact h.flag, (slot stay).2⟩, stay,
        .inl ⟨k (.inl phase_slid), g (by decide), d4, (g (by decide)).trans h4, g (by decide), g (by decide), g (by decide)⟩⟩
    · obtain ⟨o1, k1, d1, p1, y1, l1, t1, t2⟩ := went t
      obtain ⟨w2, f2, k2, m2⟩ := slip_keeps o1.world t'
      have g {a : UInt16} (m : a ∈ gripCellsAt) (n1 : a ≠ 0xD4) (n2 : a ≠ 0x0E) : c'.p.ram a = s1 a := k2 a (his_slid m) n1 n2
      have stay : ∀ a ∈ slidRest, c'.p.ram a = c.p.ram a := fun a ha => by
        obtain ⟨m1, n1, n2, _⟩ := rest (.inl ha)
        rw [← k1 a ha]; exact k2 a m1 n1 n2
      have f : Flagged c.p.ram c'.p.ram := by unfold Flagged at f2 ⊢; rw [← d1]; exact f2
      have low : 0x30 ≤ c'.p.ram 0xD4 ∧ c'.p.ram 0xD4 ≤ 0xAB :=
        flag_far h.flag.2 h.flag.1 (f.elim (fun f => .inl ⟨f.1, f.2.2⟩) fun f => .inr f.2.2)
      have own : ∀ a ∈ slipOwn, c'.p.ram a = s1 a := fun a ha => by obtain ⟨c1, _, _, _, c5, c6⟩ := slip_own a ha; exact g c1 c5 c6
      obtain ⟨sc, hs, q⟩ := o1.screen
      have on : Slips c'.p.ram := by
        refine ⟨fun d hd => ?_, by rw [own _ (by decide)]; exact o1.height, ⟨sc, hs, broad_same hs own q⟩, w2, fun d hd => by rw [m2 _ (sky_in d hd)]; exact o1.sky d hd⟩
        by_cases n : d.1 = 0x74E
        · have : d = (0x74E, .set [1]) := by
            simp only [slipHis, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd n (by dsimp only; decide)
          rw [this]; exact one_mem (last_size e.ram.1.mem).2.2
        · have : d.1 ∈ slipOwn := by
            simp only [slipHis, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl n | (dsimp only; decide)
          rw [own _ this]; exact o1.body d hd
      exact ⟨⟨on, (slot stay).1, low, (slot stay).2⟩,
        stay, .inr ⟨(k2 _ phase_slid (by decide) (by decide)).trans p1, by rw [g (by decide) (by decide) (by decide)]; exact y1, f,
          (g (by decide) (by decide) (by decide)).trans l1, (g (by decide) (by decide) (by decide)).trans t1, (g (by decide) (by decide) (by decide)).trans t2⟩⟩
  exact ⟨n1, { e with ram := ⟨e.ram.1, all⟩ }⟩

/-! ## With the clock and the digits -/

/-- Between two frames of the slide, with the clock; `$0E` is 5 as soon as the flag is down. -/
structure SlipAt (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  state : Slipping c.p.ram

theorem slip_next {c : Plan.Core} (h : SlipAt c) (h4 : c.p.ram 0x0E = 4) (l : c.p.ram 0x723 ∈ counts) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧ SlipAt c' ∧ (∀ a ∈ slidRest, c'.p.ram a = c.p.ram a) ∧
      ((SlideHeld c.p.ram c'.p.ram ∧ Phased N E (q + 1) c'.p.ram) ∨ (SlideMoved c.p.ram c'.p.ram ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have x := slip_frame h.entry coins h4 h.state l
  have y := Unit.Area.slides last_fits h.entry h.untouched (one_of h.state.calm (by simp)) h4 ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨b, s, k, m⟩ := e.ram
  obtain ⟨_, ⟨st, z, _⟩ | o⟩ := y.2 n c' t
  rotate_left
  · exact (o.ram.task_ne b.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := b }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (b.mem.glob 0x1FD))
  refine ⟨n1, Unit.count_of st.digits, ⟨e', al, st.untouched z, s⟩, k, ?_⟩
  rcases m with m | m
  · obtain ⟨i, h1, h2, h3⟩ := ph
    exact .inl ⟨m, i, h1, by omega, m.phase.trans h3⟩
  · have := ph.moved (r' := c'.p.ram) (by rw [m.phase, phaseTick_eq ph.small]) 0
    exact .inr ⟨m, this.mono (by omega) (by omega)⟩
end

#print axioms slip_next
end Smb.Level.Surface.Home
