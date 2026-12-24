import Smb.Level.Surface.CastleSlidingJoint
import Smb.Level.Surface.CastleSlidingHead
import Smb.Level.Surface.CastleSlidingTail
import Smb.Level.Surface.CastlePoleFrame
import Smb.Level.Surface.UnitStill
import Smb.Level.Surface.LastLeg

/-!
# One frame of the slide (`$0E` = 4)

`slide_frame`: from any height from `$08` to `$A1` a frame is paused, or it moves `$77F`, he goes down as `downTo` says, and the flag as `Flagged` does: `$0E` is 5 behind the
frame exactly if `$D4` was `$AA` or more. `slide_next` is the same with the clock and the digits, as `ToDoor` counts them.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room
open Smb.Bound.Sweep (Aligned)
open Map (Known)

variable {r e x y : Ram}

/-! ## The state, and what a frame does to it -/

/-- Cells that only the parts of the frame not followed here could write: his moving direction, his animation, the screen's edges, the tasks. -/
def slidRest : List UInt16 := [0x14, 0x1B, 0x45, 0x400, 0x700, 0x703, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x746, 0x747, 0x74E, 0x759]
/-- Cells his routine writes, with the value they have. -/
def slidOwn : List UInt16 := [0x1D, 0x33, 0x57, 0x6D, 0x86, 0xB5, 0x705, 0x714, 0x754]
/-- What stays as it is over the whole frame. -/
def slidStays : List UInt16 := slidMap.map (·.1) ++ (slidRest ++ slidOwn)

abbrev calm : Cells := [(0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])]

/-- Between two frames of the slide, but for `$0E` and `$723`. -/
structure Sliding (r : Ram) : Prop where
  world : World r
  on : surfaceShaft.On r
  slot : Known flagSlot r
  flag : 0x30 ≤ r 0xD4 ∧ r 0xD4 ≤ 0xAB
  calm : Known calm r

/-- A paused frame. -/
structure SlideHeld (r e : Ram) : Prop where
  phase : e 0x77F = r 0x77F
  y : e 0xCE = r 0xCE
  flag : e 0xD4 = r 0xD4
  engine : e 0x0E = 4
  lock : e 0x723 = r 0x723
  run : e 0x783 = r 0x783
  side : e 0x789 = r 0x789
/-- **A frame of the slide.** By `flag`, `$0E` is 5 behind it exactly if the flag was down (`SlideMoved.ends`). -/
structure SlideMoved (r e : Ram) : Prop where
  phase : e 0x77F = phaseTick (r 0x77F)
  y : e 0xCE ∈ downTo (r 0xCE)
  flag : Flagged r e
  lock : e 0x723 = r 0x723 + 1
  run : e 0x783 = lower (r 0x783)
  side : e 0x789 = 0

/-- **When the slide is over**, wherever he is. -/
theorem SlideMoved.ends (m : SlideMoved r e) : (e 0x0E = 5 ↔ 0xAA ≤ r 0xD4) ∧ (e 0x0E = 4 ↔ r 0xD4 < 0xAA) := by
  rcases m.flag with ⟨a, b, _⟩ | ⟨a, b, _⟩
  · exact ⟨⟨fun c => absurd (b.symm.trans c) (by decide), fun c => absurd a (UInt8.not_lt.2 c)⟩, fun _ => a, fun _ => b⟩
  · exact ⟨⟨fun _ => a, fun _ => b⟩, fun c => absurd (b.symm.trans c) (by decide), fun c => absurd c (UInt8.not_lt.2 a)⟩

/-! ## Which part touches what -/

def slidHis : List UInt16 := 0x77F :: slotAt ++ highRows.map (·.1) ++ gripCellsAt
theorem slid_loads : (slidHis.all fun a => decide (a < 0x800) && !inRanges loadRanges a) = true := by native_decide
theorem slid_clock : ((slidHis ++ sceneCells).all fun a => a == 0x77F || a == 0x783 || a == 0x789 || decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
theorem slid_flag : ((slidHis ++ sceneCells).all fun a => a == 0xD4 || a == 0x0E || decide (a < 0x800) && !inRanges flagRanges a) = true := by native_decide
theorem slid_glide : ((sceneCells ++ slidMap.map (·.1)).all fun a => decide (a < 0x800) && !inRanges slideRanges a) = true := by native_decide
theorem slid_in : ((slidHis ++ sceneCells).all fun a => slidHead.held.contains a) = true := by native_decide
theorem slid_tail : ((slidHis ++ wayHeld).all fun a => slidTail.held.contains a) = true := by native_decide
theorem slid_rows : ((rowsFrom 0).all fun d => (slidMap.map (·.1)).contains d.1) = true := by native_decide
theorem slid_fix : ((slidMap.map (·.1)).all fun a => (slidHis ++ wayHeld).contains a && (slidHis ++ sceneCells).contains a && a != 0x77F && a != 0x783 && a != 0x789 &&
  decide (a < 0x800) && !inRanges flagRanges a && !inRanges loadRanges a) = true := by native_decide
theorem slid_rest : ((slidRest ++ slidOwn).all fun a => slidHis.contains a && a != 0xD4 && a != 0x0E && a != 0x77F && a != 0x783 && a != 0x789 &&
  decide (a < 0x800) && (slidOwn.contains a || !inRanges slideRanges a)) = true := by native_decide

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slideRanges flagRanges loadRanges clockRanges

theorem glide_same (s : surfaceShaft.Step x y) {a : UInt16} (h : a ∈ sceneCells ∨ a ∈ slidMap.map (·.1)) : y a = x a := by
  have := List.all_eq_true.1 slid_glide a (List.mem_append.2 h)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact s.same a this.1 this.2
theorem flag_same (s : FlagStep x y) {a : UInt16} (h : a ∈ slidHis ∨ a ∈ sceneCells) (n1 : a ≠ 0xD4) (n2 : a ≠ 0x0E) : y a = x a := by
  have := List.all_eq_true.1 slid_flag a (List.mem_append.2 h)
  simp only [n1, n2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, false_or] at this
  exact s.same a this.1 this.2
theorem load_same (s : MapStep x y) {a : UInt16} (h : a ∈ slidHis) : y a = x a := by
  have := List.all_eq_true.1 slid_loads a h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact s.same a this.1 this.2
theorem head_in {a : UInt16} (h : a ∈ slidHis ∨ a ∈ sceneCells) : a ∈ slidHead.held := by
  simpa using List.all_eq_true.1 slid_in a (List.mem_append.2 h)
theorem down_same (d : Down slidHead x y) {a : UInt16} (h : a ∈ slidHis ∨ a ∈ sceneCells) (n1 : a ≠ 0x77F) (n2 : a ≠ 0x783) (n3 : a ≠ 0x789) : y a = x a := by
  have := List.all_eq_true.1 slid_clock a (List.mem_append.2 h)
  simp only [n1, n2, n3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq, false_or] at this
  exact d.same a (head_in h) this.1 this.2
theorem tail_in {a : UInt16} (h : a ∈ slidHis ∨ a ∈ wayHeld) : a ∈ slidTail.held := by
  simpa using List.all_eq_true.1 slid_tail a (List.mem_append.2 h)

theorem fixed {a : UInt16} (ha : a ∈ slidMap.map (·.1)) :
    (a ∈ slidHis ∨ a ∈ wayHeld) ∧ (a ∈ slidHis ∨ a ∈ sceneCells) ∧ a ≠ 0x77F ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a < 0x800 ∧ inRanges flagRanges a = false ∧ inRanges loadRanges a = false := by
  have m := List.all_eq_true.1 slid_fix a ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, List.mem_append] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨m1, m2⟩, n1⟩, n2⟩, n3⟩, l⟩, f⟩, l1⟩ := m
  exact ⟨m1, m2, n1, n2, n3, l, f, l1⟩

theorem row_in {d : UInt16 × VS} (h : d ∈ rowsFrom 0) : d.1 ∈ slidMap.map (·.1) := by simpa using List.all_eq_true.1 slid_rows d h
theorem near_rows {d : UInt16 × VS} (h : d ∈ poleMap) : d ∈ rowsFrom 0 := by
  have s : poleMap ⊆ rowsFrom 0 := by
    unfold poleMap rowsFrom
    intro d hd
    obtain ⟨i, hi, hd⟩ := List.mem_flatMap.1 hd
    have := List.mem_range.1 hi
    refine List.mem_flatMap.2 ⟨i + 8, List.mem_range.2 (by omega), ?_⟩
    simpa using hd
  exact s h

/-! ## `On` from frame to frame -/

/-- The screen's edges in `cells`. -/
theorem screen_at : (surfaceShaft.screens.all fun sc => sc.all fun d => ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16).contains d.1) = true := by native_decide

theorem On.keep (h : surfaceShaft.On r) (k : ∀ a ∈ slidHis, a ≠ 0x723 → a ≠ 0x0E → a ≠ 0x77F → a ≠ 0x783 → a ≠ 0x789 → a ≠ 0xD4 → e a = r a)
    (w : ∀ a ∈ slidMap.map (·.1), e a = r a) (l : e 0x723 ∈ locks) : surfaceShaft.On e := by
  have ce : e 0xCE = r 0xCE := k _ (by unfold slidHis; exact List.mem_append_right _ (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g {a : UInt16} (m : a ∈ gripCellsAt) (n1 : a ≠ 0x723) (n2 : a ≠ 0x0E) (n4 : a ≠ 0x783) (n5 : a ≠ 0x789) : e a = r a :=
    k a (by unfold slidHis; exact List.mem_append_right _ m) n1 n2 (by rintro rfl; revert m; decide) n4 n5 (by rintro rfl; revert m; decide)
  refine ⟨by rw [ce]; exact h.y, ?_, fun d hd => ?_⟩
  · obtain ⟨sc, hs, z, hz, q⟩ := h.here
    refine ⟨sc, hs, z, hz, fun d hd => ?_⟩
    rw [ce] at hd
    have q := q d hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · by_cases c : d.1 = 0x723
        · have : d = (0x723, .set locks) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd c (by dsimp only; decide)
          rw [this]; simpa [VS.mem] using l
        · have m : d.1 ∈ gripCellsAt ∧ d.1 ≠ 0x0E ∧ d.1 ≠ 0x783 ∧ d.1 ≠ 0x789 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)
          rw [g m.1 c m.2.1 m.2.2.1 m.2.2.2]; exact q
      · have m := List.all_eq_true.1 (List.all_eq_true.1 screen_at sc hs) d hd
        simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at m
        have m : d.1 ∈ gripCellsAt ∧ d.1 ≠ 0x723 ∧ d.1 ≠ 0x0E ∧ d.1 ≠ 0x783 ∧ d.1 ≠ 0x789 := by
          rcases m with m | m | m | m <;> rw [m] <;> decide
        rw [g m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2]; exact q
    · rw [w _ (row_in (near_rows hd))]; exact q
  · rw [w _ (row_in hd)]; exact h.map d hd

theorem lock_next : ∀ v ∈ counts, v ∈ locks ∧ v + 1 ∈ locks := by unfold counts locks; native_decide

/-- Behind his routine. -/
theorem On.step (h : surfaceShaft.On x) (l : x 0x723 ∈ counts) (s : surfaceShaft.Step x y) : surfaceShaft.On y := by
  refine ⟨downTo_low _ h.y _ s.y, ?_, fun d hd => ?_⟩
  · obtain ⟨sc, hs, z, hz, q⟩ := h.here
    obtain ⟨z', hz', a1, a2, p⟩ := s.here
    have ez : z' = z := Prod.ext (a1.symm.trans (one_of q (by simp [Shaft.cells]))) (a2.symm.trans (one_of q (by simp [Shaft.cells])))
    subst ez
    refine ⟨sc, hs, z', hz', fun d hd => ?_⟩
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · have o {a : UInt16} (m : (a, VS.set [0]) ∈ surfaceShaft.cells sc z' [x 0xCE]) (n : a < 0x800 ∧ inRanges slideRanges a = false) : y a = 0 := (s.same a n.1 n.2).trans (one_of q m)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
        · have : y 0x490 = 0xFF := one_of p (by simp [Shaft.post])
          dsimp only; rw [this]; decide
        · exact one_mem (o (by simp [Shaft.cells]) (by unfold slideRanges; decide))
        · dsimp only; rw [s.lock]; simpa [VS.mem] using (lock_next _ l).2
        · exact one_mem ((s.same 0x74E (by decide) (by unfold slideRanges; decide)).trans (one_of q (by simp [Shaft.cells])))
        · exact p _ (by simp [Shaft.post])
        · exact p _ (by simp [Shaft.post])
      · have m := List.all_eq_true.1 (List.all_eq_true.1 screen_at sc hs) d hd
        simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at m
        have m : d.1 < 0x800 ∧ inRanges slideRanges d.1 = false := by
          unfold slideRanges; rcases m with m | m | m | m <;> rw [m] <;> decide
        rw [s.same _ m.1 m.2]; exact q d (List.mem_append_left _ (List.mem_append_right _ hd))
    · rw [glide_same s (.inr (row_in (near_rows hd)))]; exact q d (List.mem_append_right _ hd)
  · rw [glide_same s (.inr (row_in hd))]; exact h.map d hd

theorem On.place (h : surfaceShaft.On r) : r 0x86 = 0x59 := by
  obtain ⟨sc, _, z, _, q⟩ := h.here
  exact one_of (v := 0x59) q (by simp [Shaft.cells, surfaceShaft])
theorem On.close (h : surfaceShaft.On r) : r 0x86 ≤ 0x6B := by rw [On.place h]; decide
/-- The cells that his routine writes and leaves as they are. -/
theorem On.still (h : surfaceShaft.On x) (s : surfaceShaft.Step x y) : ∀ a ∈ slidOwn, y a = x a := by
  obtain ⟨sc, _, z, _, q⟩ := h.here
  obtain ⟨z', _, a1, a2, p⟩ := s.here
  intro a ha
  simp only [slidOwn, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (one_of (v := 3) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := 1) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := 0) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := surfaceShaft.page) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := surfaceShaft.pixel) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := 1) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := 0) p (by simp [Shaft.post])).trans (one_of q (by simp [Shaft.cells])).symm
  · exact (one_of (v := z'.2) p (by simp [Shaft.post])).trans a2.symm
  · exact (one_of (v := z'.1) p (by simp [Shaft.post])).trans a1.symm

/-! ## The world through the second half -/

theorem World.held (h : World r) (s : slidTail.Still r e) : World e := by
  have k : ∀ a ∈ wayHeld, e a = r a := fun a ha => s.1 a (tail_in (.inr ha))
  refine ⟨fun d hd => ?_, way_same h.way k, h.count.keep (fun a ha => k a (List.mem_append_left _ (List.mem_append_right _ ha))) (k _ (by simp [wayHeld]))
    (s.1 _ (tail_in (.inl (by unfold slidHis; exact List.mem_append_right _ (by decide)))))⟩
  rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd' | hd'
  · exact loose_mem s.2 hd' (h.idle d hd)
  · have c : d.1 ∈ wayHeld := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> simp [wayHeld]
    rw [k _ c]; exact h.idle d hd
theorem scene_ne : (sceneCells.all fun a => a != 0xD4 && a != 0x0E) = true := by native_decide
theorem World.flagged (h : World x) (s : FlagStep x y) : World y := by
  refine h.same (fun a ha => ?_) (flag_same s (.inl (by unfold slidHis; exact List.mem_append_right _ (by decide))) (by decide) (by decide))
  have := List.all_eq_true.1 scene_ne a ha
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact flag_same s (.inr ha) this.1 this.2
theorem World.loaded (h : World x) (j : MapStep x y) : World y := by
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges loadRanges d.1) = true) : ∀ d ∈ l, y d.1 = x d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  exact ⟨fun d hd => by rw [spare idle_spare d hd]; exact h.idle d hd, fun d hd => by rw [spare way_spare d hd]; exact h.way d hd, j.goes⟩

theorem his_slid {a : UInt16} (h : a ∈ gripCellsAt) : a ∈ slidHis := by unfold slidHis; exact List.mem_append_right _ h
theorem slot_slid {a : UInt16} (h : a ∈ slotAt) : a ∈ slidHis := by
  unfold slidHis; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ h))
theorem phase_slid : (0x77F : UInt16) ∈ slidHis := by unfold slidHis; exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

def slidEnd : List (Station last) := [(.must, flagJoint flag_table, slidTail), (.must, countJ, slidTail)]

/-- **The second half**: the flag, and the loader. -/
theorem slid_keeps (w : World r) (t : Trip true true slidTail (effs2 slidEnd) r e) :
    World e ∧ Flagged r e ∧ (∀ a ∈ slidHis, a ≠ 0xD4 → a ≠ 0x0E → e a = r a) ∧ ∀ a ∈ slidMap.map (·.1), e a = r a := by
  rcases t with t | t | ⟨a, b, s1, f, t⟩
  · cases t.1
  · cases t.1
  rcases t with t | t | ⟨u, v, s2, j, t⟩
  · cases t.1
  · cases t.1
  have f : FlagStep a b := f
  have j : MapStep u v := j
  have s3 : slidTail.Still v e := t.2
  have w1 := (w.held s1).flagged f
  have w2 := (w1.held s2).loaded j
  have back (i : UInt16) (hi : i ∈ slidHis) : e i = b i := (s3.1 i (tail_in (.inl hi))).trans ((load_same j hi).trans (s2.1 i (tail_in (.inl hi))))
  have his (i : UInt16) (hi : i ∈ slidHis) (n1 : i ≠ 0xD4) (n2 : i ≠ 0x0E) : e i = r i :=
    (back i hi).trans ((flag_same f (.inl hi) n1 n2).trans (s1.1 i (tail_in (.inl hi))))
  refine ⟨w2.held s3, ?_, his, fun i hi => ?_⟩
  · have g := f.flag
    unfold Flagged at g ⊢
    rw [back 0x0E (his_slid (by decide)), back 0xD4 (slot_slid (by decide)), ← s1.1 0xD4 (tail_in (.inl (slot_slid (by decide))))]
    exact g
  · obtain ⟨m1, _, _, _, _, l, f1, l1⟩ := fixed hi
    exact (s3.1 i (tail_in m1)).trans ((j.same i l l1).trans ((s2.1 i (tail_in m1)).trans ((f.same i l f1).trans (s1.1 i (tail_in m1)))))

/-- What the second half asks for. -/
theorem slid_needs (w : World r) (h : 0x30 ≤ r 0xD4 ∧ r 0xD4 ≤ 0xAB) : Needs2 slidTail slidEnd r := by
  refine ⟨fun e => (by cases e), fun a s1 => ⟨?_, fun b f => ⟨fun e => (by cases e), fun u s2 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
  · show 0x30 ≤ a 0xD4 ∧ a 0xD4 ≤ 0xAB
    rw [s1.1 0xD4 (tail_in (.inl (slot_slid (by decide))))]; exact h
  · have f : FlagStep a b := f
    exact (((w.held s1).flagged f).held s2).count

/-! ## The frame -/

theorem slid_kinds (b : UInt8) (hb : b = 4 ∨ b = 0) :
    last.Kinds slidWatch (stSlid (pressed b)) (0xAEF6, lastSlid) slidHead (threeOf slidHead (slideJoint surface_tables b)) slidTail slidEnd where
  start := last_slidStart
  gate := ⟨_, last_slidGate⟩
  head := by
    rcases hb with rfl | rfl
    · exact ⟨_, last_slidHead4⟩
    · exact ⟨_, last_slidHead0⟩
  tail := ⟨_, last_slidTail⟩
  within := by
    have : ∀ b ∈ ([4, 0] : List UInt8), (slidHead.cells ++ (stSlid (pressed b)).map (·.1)).all slidWatch.contains = true := List.all_eq_true.1 slid_within
    exact this b (by rcases hb with rfl | rfl <;> decide)
  ext := Area.routine last_loader
  low := last_low

theorem button_of (y : UInt8) : button y = 4 ∨ button y = 0 := by unfold button; split <;> simp

theorem flag_far {u v : UInt8} (h : u ≤ 0xAB) (lo : 0x30 ≤ u) (s : u < 0xAA ∧ (v = u + 1 ∨ v = u + 2) ∨ v = u) : 0x30 ≤ v ∧ v ≤ 0xAB := by
  rcases s with ⟨a, rfl | rfl⟩ | rfl
  · constructor <;> bv_decide
  · constructor <;> bv_decide
  · exact ⟨lo, h⟩

/-- In front of his routine. -/
theorem Sliding.down (h : Sliding r) (l : r 0x723 ∈ counts) (d : Down slidHead r x) : World x ∧ surfaceShaft.On x := by
  have scene : (sceneCells.all fun a => a != 0x77F && a != 0x783 && a != 0x789) = true := by native_decide
  refine ⟨h.world.same (fun a ha => ?_) (down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)),
    On.keep h.on (fun a ha n1 _ n3 n4 n5 _ => down_same d (.inl ha) n3 n4 n5) (fun a ha => ?_)
      (by rw [down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)]; exact (lock_next _ l).1)⟩
  · have m := List.all_eq_true.1 scene a ha
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at m
    exact down_same d (.inr ha) m.1.1 m.1.2 m.2
  · have f := fixed ha
    exact down_same d f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1

theorem rest {a : UInt16} (ha : a ∈ slidRest ∨ a ∈ slidOwn) :
    a ∈ slidHis ∧ a ≠ 0xD4 ∧ a ≠ 0x0E ∧ a ≠ 0x77F ∧ a ≠ 0x783 ∧ a ≠ 0x789 ∧ a < 0x800 ∧ (a ∈ slidOwn ∨ inRanges slideRanges a = false) := by
  have m := List.all_eq_true.1 slid_rest a (List.mem_append.2 ha)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨m1, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, l⟩, o⟩ := m
  exact ⟨m1, n1, n2, n3, n4, n5, l, o⟩

theorem Sliding.start (h : Sliding r) (h4 : r 0x0E = 4) (coins : Known slotCells r) {b : UInt8} (hb : button (r 0xCE) = b) :
    ∀ d ∈ stSlid (pressed b), d.2.mem (r d.1) = true := by
  intro d hd
  unfold stSlid slidMap at hd
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | (((hd | hd) | hd) | hd) | hd | hd
  · exact one_mem h4
  · exact coins d hd
  · rcases hd with rfl | hd
    · show (VS.set (pressed b)).mem (r 0xCE) = true
      have : r 0xCE ∈ pressed b := List.mem_filter.2 ⟨h.on.y, by simpa using hb⟩
      simpa [VS.mem] using this
    · exact h.calm d (by simpa using hd)
  · exact h.slot d hd
  · exact h.world.idle d hd
  · exact h.world.way d hd
  · unfold highRows at hd
    exact h.on.map d (List.mem_filter.1 hd).1

/-- **One frame of the slide.** -/
theorem slide_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h4 : c.p.ram 0x0E = 4) (h : Sliding c.p.ram)
    (l : c.p.ram 0x723 ∈ counts) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Sliding r ∧ (∀ a ∈ slidStays, r a = c.p.ram a) ∧ (SlideHeld c.p.ram r ∨ SlideMoved c.p.ram r)) c' := by
  have went {e : Ram} (t : Trip false true slidHead (effs2 (threeOf slidHead (slideJoint surface_tables (button (c.p.ram 0xCE))))) c.p.ram e) :
      World e ∧ surfaceShaft.On e ∧ (∀ a ∈ slidStays, e a = c.p.ram a) ∧ e 0xD4 = c.p.ram 0xD4 ∧ e 0x77F = phaseTick (c.p.ram 0x77F) ∧ e 0xCE ∈ downTo (c.p.ram 0xCE) ∧
        e 0x723 = c.p.ram 0x723 + 1 ∧ e 0x783 = lower (c.p.ram 0x783) ∧ e 0x789 = 0 := by
    obtain ⟨x, y, d, eff, st⟩ := three_through t
    have s : surfaceShaft.Step x y := eff
    obtain ⟨wx, ox⟩ := h.down l d
    have lx : x 0x723 = c.p.ram 0x723 := down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)
    have cx : x 0xCE = c.p.ram 0xCE := down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)
    have oy := On.step ox (by rw [lx]; exact l) s
    have wy : World y := wx.near (fun a ha => glide_same s (.inl ha)) (On.close ox) (On.close oy)
    have k {a : UInt16} (m : a ∈ slidHis ∨ a ∈ sceneCells) : e a = y a := st.1 a (head_in m)
    have g {a : UInt16} (m : a ∈ gripCellsAt) : e a = y a := k (.inl (his_slid m))
    have fix {a : UInt16} (ha : a ∈ slidMap.map (·.1)) : e a = y a := k (fixed ha).2.1
    refine ⟨wy.same (fun a ha => k (.inr ha)) (g (by decide)), On.keep oy (fun a ha _ _ _ _ _ _ => k (.inl ha)) (fun a ha => fix ha) ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g (by decide), s.lock, lx]; exact (lock_next _ l).2
    · rcases List.mem_append.1 (show a ∈ slidMap.map (·.1) ++ (slidRest ++ slidOwn) from ha) with ha | ha
      · have f := fixed ha
        rw [fix ha, glide_same s (.inr ha)]; exact down_same d f.2.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2.1
      · obtain ⟨m1, _, _, n3, n4, n5, lt, o⟩ := rest (List.mem_append.1 ha)
        have e1 : y a = x a := o.elim (On.still ox s a) (s.same a lt)
        rw [k (.inl m1), e1]; exact down_same d (.inl m1) n3 n4 n5
    · rw [k (.inl (slot_slid (by decide))), s.same 0xD4 (by decide) (by unfold slideRanges; decide)]
      exact down_same d (.inl (slot_slid (by decide))) (by decide) (by decide) (by decide)
    · rw [k (.inl phase_slid), s.same 0x77F (by decide) (by unfold slideRanges; decide)]; exact d.phase (head_in (.inl phase_slid))
    · rw [g (by decide), ← cx]; exact s.y
    · rw [g (by decide), s.lock, lx]
    · rw [g (by decide), s.same 0x783 (by decide) (by unfold slideRanges; decide)]; exact d.t783 (head_in (.inl (his_slid (by decide))))
    · rw [g (by decide)]; exact s.side
  have x := (slid_kinds _ (button_of (c.p.ram 0xCE))).route he (h.start h4 coins rfl)
    (three_needs fun x d => ⟨(h.down l d).2, by rw [down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)]; exact l,
      by rw [down_same d (.inl (his_slid (by decide))) (by decide) (by decide) (by decide)]⟩)
    fun _ _ _ t => slid_needs (went t).1 (by rw [(went t).2.2.2.1]; exact h.flag)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  have slot {e : Ram} (k : ∀ a ∈ slidStays, e a = c.p.ram a) : Known flagSlot e ∧ Known calm e := by
    have k' {a : UInt16} (m : a ∈ slidRest) : e a = c.p.ram a := k a (List.mem_append_right _ (List.mem_append_left _ m))
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · have : d.1 ∈ slidRest := by
        simp only [flagSlot, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> (dsimp only; decide)
      rw [k' this]; exact h.slot d hd
    · have : d.1 ∈ slidRest := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> (dsimp only; decide)
      rw [k' this]; exact h.calm d hd
  have all : Sliding c'.p.ram ∧ (∀ a ∈ slidStays, c'.p.ram a = c.p.ram a) ∧ (SlideHeld c.p.ram c'.p.ram ∨ SlideMoved c.p.ram c'.p.ram) := by
    rcases e.ram.2 with t | ⟨s1, _, t, t'⟩
    · have st := three_halt t
      have k {a : UInt16} (m : a ∈ slidHis ∨ a ∈ sceneCells) : c'.p.ram a = c.p.ram a := st.1 a (head_in m)
      have g {a : UInt16} (m : a ∈ gripCellsAt) : c'.p.ram a = c.p.ram a := k (.inl (his_slid m))
      have stay : ∀ a ∈ slidStays, c'.p.ram a = c.p.ram a := fun a ha => by
        rcases List.mem_append.1 (show a ∈ slidMap.map (·.1) ++ (slidRest ++ slidOwn) from ha) with ha | ha
        · exact k (fixed ha).2.1
        · exact k (.inl (rest (List.mem_append.1 ha)).1)
      have d4 : c'.p.ram 0xD4 = c.p.ram 0xD4 := k (.inl (slot_slid (by decide)))
      exact ⟨⟨h.world.same (fun a ha => k (.inr ha)) (g (by decide)), On.keep h.on (fun a ha _ _ _ _ _ _ => k (.inl ha)) (fun a ha => k (fixed ha).2.1)
        (by rw [g (by decide)]; exact (lock_next _ l).1), (slot stay).1, by rw [d4]; exact h.flag, (slot stay).2⟩, stay,
        .inl ⟨k (.inl phase_slid), g (by decide), d4, (g (by decide)).trans h4, g (by decide), g (by decide), g (by decide)⟩⟩
    · obtain ⟨w1, o1, k1, d1, p1, y1, l1, t1, t2⟩ := went t
      obtain ⟨w2, f2, k2, m2⟩ := slid_keeps w1 t'
      have g {a : UInt16} (m : a ∈ gripCellsAt) (n1 : a ≠ 0xD4) (n2 : a ≠ 0x0E) : c'.p.ram a = s1 a := k2 a (his_slid m) n1 n2
      have stay : ∀ a ∈ slidStays, c'.p.ram a = c.p.ram a := fun a ha => by
        rw [← k1 a ha]
        rcases List.mem_append.1 (show a ∈ slidMap.map (·.1) ++ (slidRest ++ slidOwn) from ha) with ha | ha
        · exact m2 a ha
        · obtain ⟨m1, n1, n2, _⟩ := rest (List.mem_append.1 ha)
          exact k2 a m1 n1 n2
      have f : Flagged c.p.ram c'.p.ram := by unfold Flagged at f2 ⊢; rw [← d1]; exact f2
      have low : 0x30 ≤ c'.p.ram 0xD4 ∧ c'.p.ram 0xD4 ≤ 0xAB :=
        flag_far h.flag.2 h.flag.1 (f.elim (fun f => .inl ⟨f.1, f.2.2⟩) fun f => .inr f.2.2)
      exact ⟨⟨w2, On.keep o1 (fun a ha _ n2 _ _ _ n6 => k2 a ha n6 n2) m2 (by rw [g (by decide) (by decide) (by decide), l1]; exact (lock_next _ l).2), (slot stay).1, low, (slot stay).2⟩,
        stay, .inr ⟨(k2 _ phase_slid (by decide) (by decide)).trans p1, by rw [g (by decide) (by decide) (by decide)]; exact y1, f,
          (g (by decide) (by decide) (by decide)).trans l1, (g (by decide) (by decide) (by decide)).trans t1, (g (by decide) (by decide) (by decide)).trans t2⟩⟩
  exact ⟨n1, { e with ram := ⟨e.ram.1, all⟩ }⟩

/-! ## With the clock and the digits -/

/-- Between two frames of the slide, with the clock; `$0E` is 5 as soon as the flag is down. -/
structure SlideAt (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  state : Sliding c.p.ram

/-- **`slide_frame` with the clock and the digits.** -/
theorem slide_next {c : Plan.Core} (h : SlideAt c) (h4 : c.p.ram 0x0E = 4) (l : c.p.ram 0x723 ∈ counts) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧ SlideAt c' ∧ (∀ a ∈ slidStays, c'.p.ram a = c.p.ram a) ∧
      ((SlideHeld c.p.ram c'.p.ram ∧ Phased N E (q + 1) c'.p.ram) ∨ (SlideMoved c.p.ram c'.p.ram ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have x := slide_frame h.entry coins h4 h.state l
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

#print axioms slide_next
end Smb.Level.Surface.Home
