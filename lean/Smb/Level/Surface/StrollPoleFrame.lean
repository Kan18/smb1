import Smb.Level.Surface.StrollFlat
import Smb.Level.Surface.StrollPoleHead
import Smb.Level.Surface.StrollPoleJoint
import Smb.Level.Surface.StrollShove

/-!
# One frame on the pole with `$0E` = 5, at any height

`cling_frame`: from `Cling` a frame is paused, or a movement (`PoleMove`): he hangs, or goes over to `$C67`, or comes off at `$C6B` (`Foot`), where `clear_frame` begins. His
size, `$747` and what stands there are free. Which of the three it is depends on `$789` alone.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Map (Known)
open Smb.Bound.SpeedLink (HC hc)

variable {r e s x y z : Ram}

/-! ## The stations -/

def poleHeadJs : List (Station last) :=
  [(.must, pauseJoint last last_limits, poleHead5), (.gate, masterJ, poleHead5), (.must, clingJoint, polePast5), (.must, poleFeetJoint, polePast5)]

theorem pole5_kinds : last.Kinds poleWatch5 stClear (0xAEF6, lastClear) poleHead5 poleHeadJs clearTail clearTailJs where
  start := pole5_start
  gate := ⟨_, pole5_gate⟩
  head := ⟨_, pole5_head⟩
  tail := ⟨_, clear_tail⟩
  within := pole5_within
  ext := Area.routine last_loader
  low := last_low

theorem pole5_watches : Watches poleHead5 := fun a ha => List.mem_cons_of_mem _ (clear_watches a ha)

/-! ## What the frame says of him -/

/-- What no frame on the pole changes: his moving direction, his fraction, his animation, the screen. -/
def poleKept : List UInt16 := [0x45, 0x400, 0x700, 0x703, 0x759, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D]
/-- All that is followed of him through the frame. -/
def poleAll : List UInt16 := clingOwn.filter (· != 0x746) ++ poleKept ++ [0x9F, 0x433, 0x70A, 0x3A1, 0x747, 0x77F]

/-- `$789` when his routine runs. -/
def sideOf (r : Ram) : UInt8 := if r 0x747 ≤ 1 then lower (r 0x789) else r 0x789

/-- **Off the pole**, at rest at pixel `$C6B`, over the block or on it: where the walk begins. -/
structure Foot (e : Ram) : Prop where
  shoved : Shoved e
  /-- With the screen's left edge from `$B80` on, nothing will push him. -/
  clear : 0xB80 ≤ (hc e).L → Clear e
  spot : e 0x86 = 0x6B
  rest : e 0x57 = 0 ∧ e 0x705 = 0
  face : e 0x33 = 2
  side : e 0x789 = 0x18
  /-- On the block he stands. -/
  stands : e 0xCE = 0xA0 → e 0x1D = 0

theorem Foot.of (amb : Ambling e) (place : (hc e).P = 0xC6B ∧ (hc e).D < 0xF0 ∧ 1 ≤ (hc e).D) (w : World e) (sky : Known clearSky e) (one : e 0xB5 = 1) (state : e 0x1D = 0 ∨ e 0x1D = 2)
    (fall : gentle (e 0x9F) (e 0x433) (e 0x70A) = true) (low : e 0xCE ≤ floorAt e) (v0 : e 0x9F = 0) (spot : e 0x86 = 0x6B) (rest : e 0x57 = 0 ∧ e 0x705 = 0) (face : e 0x33 = 2)
    (side : e 0x789 = 0x18) (stands : e 0xCE = 0xA0 → e 0x1D = 0) : Foot e := by
  have load : Loads 647 0 e := by
    have l := w.count.2
    rwa [spot, show (0x6B : UInt8).toNat - 0x6B = 0 from rfl] at l
  obtain ⟨g1, g2, g3⟩ := place
  exact ⟨⟨amb, g3, UInt16.le_of_lt g2, .inl g2, ⟨w.idle, w.way, sky⟩, ⟨0, load, by rw [g1]; decide, fun _ => by omega⟩, one, state, fall, low, fun _ => v0⟩,
    fun left => ⟨amb, g2, left, w, sky, one, state, fall, low, fun _ => v0, fun g => absurd (spot.symm.trans g) (by decide)⟩, spot, rest, face, side, stands⟩

/-- **A movement on the pole.** -/
inductive PoleMove (r e : Ram) : Prop
  | hangs : sideOf r ≠ 0 → e 0x789 = sideOf r → e 0x86 = r 0x86 → Cling e → PoleMove r e
  | over : sideOf r = 0 → r 0x86 = 0x59 → e 0x86 = 0x67 → e 0x789 = 0x18 → Cling e → PoleMove r e
  | off : sideOf r = 0 → r 0x86 = 0x67 → Foot e → PoleMove r e

/-- **What a frame on the pole does.** -/
inductive Clung (r e : Ram) : Prop
  | paused : (∀ a ∈ poleAll, e a = r a) → Cling e → Clung r e
  | moved : MasterTick r e → (∀ a ∈ poleKept, e a = r a) → e 0xCE = settled (r 0xCE) → PoleMove r e → Clung r e

/-! ## The lists -/

theorem pole_cells : ∀ a ∈ poleAll, a ∈ poleHead5.held ∧ a ∈ polePast5.held ∧ a < 0x800 ∧ (a ∈ clearOwn ∨ a ∈ strollTail.held ∨ a = 0x723) := by
  have h : (poleAll.all fun a => poleHead5.held.contains a && polePast5.held.contains a && decide (a < 0x800) && (clearOwn.contains a || strollTail.held.contains a || a == 0x723)) = true := by
    native_decide
  simpa [and_assoc, or_assoc] using h
theorem pole_scene : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → a ∈ poleHead5.held ∧ a ∈ polePast5.held ∧ a < 0x800 ∧ inRanges masterRanges a = false ∧ inRanges goesRanges a = false ∧
    inRanges poleFeetRanges a = false := by
  have h : ((sceneCells ++ skyAt).all fun a => poleHead5.held.contains a && polePast5.held.contains a && decide (a < 0x800) && !inRanges masterRanges a && !inRanges goesRanges a &&
    !inRanges poleFeetRanges a) = true := by native_decide
  intro a ha
  simpa [and_assoc] using List.all_eq_true.1 h a (by simpa using ha)

theorem area_in : (0x74E : UInt16) ∈ sceneCells := by
  have : sceneCells.contains 0x74E = true := by native_decide
  exact List.contains_iff_mem.1 this
theorem lower_mono (u v : UInt8) (h : u ≤ v) : lower u ≤ lower v := by
  have e (u : UInt8) : lower u = if u = 0 then 0 else u - 1 := by
    unfold lower
    by_cases z : u = 0
    · rw [z]; rfl
    · rw [ite_eq_left (by simpa using z), ite_eq_right z]
  rw [e, e]; split <;> split <;> bv_decide

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt

theorem Cling.move (h : Cling r) (k : ∀ a ∈ clingOwn, a ≠ 0x789 → a ≠ 0x783 → e a = r a) (w : ∀ a, a ∈ sceneCells ∨ a ∈ skyAt → e a = r a) (side : e 0x789 ≤ 0x18)
    (run : e 0x783 ≤ 0x18 ∧ (e 0x86 = 0x67 → e 0x783 ≤ e 0x789)) : Cling e := by
  have k {a : UInt16} (m : a ∈ clingOwn) (n1 : a ≠ 0x789) (n2 : a ≠ 0x783) := k a m n1 n2
  have l : (hc e).L = (hc r).L ∧ (hc e).R = (hc r).R := by
    simp only [hc, HC.L, HC.R, k (a := 0x71A) (by decide) (by decide) (by decide), k (a := 0x71B) (by decide) (by decide) (by decide),
      k (a := 0x71C) (by decide) (by decide) (by decide), k (a := 0x71D) (by decide) (by decide) (by decide), and_self]
  refine ⟨(k (by decide) (by decide) (by decide)).trans h.engine, (k (by decide) (by decide) (by decide)).trans h.task, fun d hd => ?_, ?_, by rw [k (by decide) (by decide) (by decide)]; exact h.height,
    side, run, by rw [l.1, l.2]; exact h.edge, by rw [l.1]; exact h.screen, h.world.same (fun a ha => w a (.inl ha)) (k (by decide) (by decide) (by decide)),
    fun d hd => by rw [w _ (.inr (sky_in d hd))]; exact h.sky d hd⟩
  · have : e d.1 = r d.1 := by
      simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact w _ (.inl area_in) | (exact k (by decide) (by decide) (by decide))
    rw [this]; exact h.body d hd
  · obtain ⟨p, hp, a, b⟩ := h.place
    exact ⟨p, hp, (k (by decide) (by decide) (by decide)).trans a, (k (by decide) (by decide) (by decide)).trans b⟩

/-- In front of his routine. -/
theorem Cling.down (h : Cling r) (d : FreeDown poleHead5 r x) : Cling x ∧ x 0x789 = sideOf r ∧ ∀ a ∈ poleAll, a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) → x a = r a := by
  have side : x 0x789 = sideOf r ∧ (x 0x783 = lower (r 0x783) ∧ x 0x789 = lower (r 0x789) ∨ x 0x783 = r 0x783 ∧ x 0x789 = r 0x789) := by
    unfold sideOf
    rcases d.side with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [ite_eq_left a]; exact ⟨c, .inl ⟨b, c⟩⟩
    · rw [ite_eq_right (by intro h; have := UInt8.le_trans a h; exact absurd this (by decide))]; exact ⟨c, .inr ⟨b, c⟩⟩
  have old : ∀ a ∈ poleAll, a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) → x a = r a := fun a ha n => by
    have c : ∀ a ∈ poleAll, a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) → inRanges masterRanges a = false := by decide
    exact d.same a (pole_cells a ha).1 (pole_cells a ha).2.2.1 (c a ha n)
  have wide : x 0x86 = r 0x86 := old _ (by decide) (by decide)
  have task : x 0x746 = r 0x746 := d.same _ (by decide) (by decide) (by decide)
  refine ⟨h.move (fun a ha n1 n2 => ?_) (fun a ha => d.same a (pole_scene a ha).1 (pole_scene a ha).2.2.1 (pole_scene a ha).2.2.2.1) ?_ ?_, side.1, old⟩
  · by_cases t : a = 0x746
    · rw [t]; exact task
    · refine old a (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using t⟩))) ?_
      have c : ∀ a ∈ clingOwn, a ≠ 0x789 → a ≠ 0x783 → a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) := by decide
      exact c a ha n1 n2
  · rcases side.2 with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b]
    · exact lower_le h.side
    · exact h.side
  · rcases side.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, wide]
    · exact ⟨lower_le h.run.1, fun q => lower_mono _ _ (h.run.2 q)⟩
    · exact h.run

/-- Behind his routine. -/
theorem Cling.loosed (h : Cling x) (st : ClingStep x y) : Loosed y := by
  have old {a : UInt16} (l : a < 0x800) (n : inRanges goesRanges a = false) : y a = x a := st.same a l n
  have post : ∃ p : UInt8 × UInt8, (p ∈ spots ∨ p = (0x6B, 2)) ∧ Known (clingPost p.1 p.2) y := by
    rcases st.move with ⟨_, _, p, hp, _, q⟩ | ⟨_, _, p, hp, _, q⟩
    · exact ⟨p, .inl hp, q⟩
    · have on : ∀ p ∈ spots, (onward p.1, (2 : UInt8)) ∈ spots ∨ (onward p.1, (2 : UInt8)) = (0x6B, 2) := by decide
      exact ⟨(onward p.1, 2), on p hp, q⟩
  obtain ⟨p, hp, q⟩ := post
  have at5 : At5 y p := ⟨one_of q (by simp [clingPost]), one_of q (by simp [clingPost])⟩
  obtain ⟨sc, hs, ks⟩ := shots_of h.edge h.screen
  refine ⟨fun d hd => ?_, ⟨one_of q (by simp [clingPost]), one_of q (by simp [clingPost])⟩, hp.imp (fun hp => ⟨p, hp, at5⟩) (fun q => by rw [q] at at5; exact at5), by rw [st.height]; exact h.height,
    ⟨sc, hs, fun d hd => ?_⟩, fun d hd => ?_⟩
  · have b := h.body d hd
    simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | (refine q _ ?_; simp [clingPost]; done)
      | (dsimp only at b ⊢; rw [old (by decide) (by decide)]; exact b)
  · have : d.1 ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16) := by
      simp only [allShots, shots, edgeShot, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> simp)
    have c : ∀ a ∈ ([0x71A, 0x71B, 0x71C, 0x71D] : List UInt16), a < 0x800 ∧ inRanges goesRanges a = false := by decide
    rw [old (c _ this).1 (c _ this).2]; exact ks d hd
  · have m := h.map d hd
    have : d.1 ∈ sceneCells ∨ d.1 ∈ skyAt := by
      have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
      exact (List.mem_append.1 hd).imp (fun h => way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩))) (sky_in d)
    rw [old (pole_scene _ this).2.2.1 (pole_scene _ this).2.2.2.2.1]; exact m

/-! ## Through the frame -/

theorem Loosed.same (l : Loosed y) (k : polePast5.Still y z) : Loosed z := by
  have o {a : UInt16} (h : a ∈ polePast5.held) : z a = y a := k.1 a h
  obtain ⟨sc, hs, ks⟩ := l.shot
  refine ⟨fun d hd => ?_, ⟨(o (by decide)).trans l.still.1, (o (by decide)).trans l.still.2⟩, ?_, by rw [o (by decide)]; exact l.height, ⟨sc, hs, fun d hd => ?_⟩, fun d hd => ?_⟩
  · have : d.1 ∈ polePast5.held := by
      simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (pole_scene _ (.inl area_in)).2.1 | (dsimp only; decide)
    rw [o this]; exact l.body d hd
  · have a : z 0x86 = y 0x86 := o (by decide)
    have b : z 0x33 = y 0x33 := o (by decide)
    unfold At5; rw [a, b]; exact l.place
  · have : d.1 ∈ polePast5.held := by
      simp only [allShots, shots, edgeShot, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
    rw [o this]; exact ks d hd
  · have : d.1 ∈ sceneCells ∨ d.1 ∈ skyAt := by
      have hd : d ∈ way ++ clearSky := by unfold clearMap at hd; exact hd
      exact (List.mem_append.1 hd).imp (fun h => way_in (List.mem_append_right _ (List.mem_map.2 ⟨d, h, rfl⟩))) (sky_in d)
    rw [o (pole_scene _ this).2.1]; exact l.map d hd

theorem pole_through (t : Trip false true poleHead5 (effs2 poleHeadJs) r s) : ∃ x y y' z, FreeDown poleHead5 r x ∧ ClingStep x y ∧ polePast5.Still y y' ∧ PoleFeet y' z ∧ polePast5.Still z s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, y, s3, st, t⟩ := t.must
  obtain ⟨y', z, s4, feet, t⟩ := t.must
  exact ⟨x, y, y', z, .of pole5_watches (s1.trans s2) down s3, st, s4, feet, t.2⟩

theorem pole_halt (t : Trip true false poleHead5 (effs2 poleHeadJs) r e) : poleHead5.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  obtain ⟨p, z, s4, _, t⟩ := t.must
  cases t.1

/-- The second half leaves the lock of the scroll alone too. -/
theorem tail_lock (t : Trip true true clearTail (effs2 clearTailJs) s e) : e 0x723 = s 0x723 := by
  obtain ⟨u, v, s1, j, t⟩ := t.must
  have j : MapStep u v := j
  have s2 : clearTail.Still v e := t.2
  have m : (0x723 : UInt16) ∈ clearTail.held := List.contains_iff_mem.1 (by native_decide : clearTail.held.contains 0x723 = true)
  exact (s2.1 _ m).trans ((j.same _ (by decide) (by native_decide)).trans (s1.1 _ m))

theorem onto_c (a : HC) (pg : a.pg = 0x0C) (px : a.px = 0x6B) (e : a.R = a.L + 255) (pl : a.plat = 0) (lo : 0xB7C ≤ a.L) (hi : a.L ≤ 0xC49) :
    Stride.edge a = true ∧ Stride.shown a = true ∧ a.P = 0xC6B ∧ a.D < 0xF0 ∧ 1 ≤ a.D := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [Stride.edge, Stride.shown, HC.L, HC.R, HC.P, HC.D, Smb.Bound.SpeedLink.pos16, Bool.and_eq_true, beq_iff_eq] at *
  bv_decide

theorem pulls_rest : ∀ d ∈ Home.pulls, gentle 0 0 d = true ∧ Fall.vOk 0 0 d = true := by decide

/-- **What the whole movement does.** `x`: in front of his routine, `y`, `y'`: behind it, `z`: behind the collision, `e`: at the end of the frame. -/
theorem Cling.moves (h : Cling r) (d : FreeDown poleHead5 r x) (st : ClingStep x y) (s4 : polePast5.Still y y') (feet : PoleFeet y' z) (m : last.Mem e)
    (k : ∀ a ∈ poleAll, e a = z a) (task : e 0x746 = 0) (w : World e) (sky : Known clearSky e) :
    MasterTick r e ∧ (∀ a ∈ poleKept, e a = r a) ∧ e 0xCE = settled (r 0xCE) ∧ PoleMove r e := by
  obtain ⟨hx, side, old⟩ := h.down d
  have o {a : UInt16} (ha : a ∈ poleAll) : e a = z a := k a ha
  have o4 {a : UInt16} (ha : a ∈ poleAll) : y' a = y a := s4.1 a (pole_cells a ha).2.1
  -- the cells that neither his routine nor the collision writes
  have free {a : UInt16} (ha : a ∈ ([0x45, 0x400, 0x700, 0x703, 0x759, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x723, 0x783, 0x747, 0x77F, 0x70A] : List UInt16)) : e a = x a := by
    have c : ∀ a ∈ ([0x45, 0x400, 0x700, 0x703, 0x759, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x723, 0x783, 0x747, 0x77F, 0x70A] : List UInt16),
        a ∈ poleAll ∧ a < 0x800 ∧ inRanges goesRanges a = false ∧ inRanges poleFeetRanges a = false := by decide
    obtain ⟨c1, c2, c3, c4⟩ := c a ha
    exact (o c1).trans ((feet.same a c2 c4).trans ((o4 c1).trans (st.same a c2 c3)))
  have t789 : e 0x789 = y 0x789 := (o (by decide)).trans ((feet.same _ (by decide) (by decide)).trans (o4 (by decide)))
  have ce : y' 0xCE = r 0xCE := (o4 (by decide)).trans (st.height.trans (old _ (by decide) (by decide)))
  have x86 : x 0x86 = r 0x86 := old _ (by decide) (by decide)
  have edges : (hc e).L = (hc x).L ∧ (hc e).R = (hc x).R := by
    simp only [hc, HC.L, HC.R, free (a := 0x71A) (by decide), free (a := 0x71B) (by decide), free (a := 0x71C) (by decide), free (a := 0x71D) (by decide), and_self]
  have tick : MasterTick r e := by
    have k7 := free (a := 0x747) (by decide); have k9 := free (a := 0x77F) (by decide)
    cases d.tick with
    | runs h1 h2 h3 => exact .runs h1 (k7.trans h2) (k9.trans h3)
    | stands h1 h2 h3 => exact .stands h1 (k7.trans h2) (k9.trans h3)
  have kept : ∀ a ∈ poleKept, e a = r a := fun a ha => by
    have c : ∀ a ∈ poleKept, a ∈ ([0x45, 0x400, 0x700, 0x703, 0x759, 0x70B, 0x71A, 0x71B, 0x71C, 0x71D, 0x723, 0x783, 0x747, 0x77F, 0x70A] : List UInt16) ∧ a ∈ poleAll ∧
      a ∉ ([0x747, 0x77F, 0x783, 0x789] : List UInt16) := by decide
    obtain ⟨c1, c2, c3⟩ := c a ha
    exact (free c1).trans (old a c2 c3)
  have five : e 0x0E = 5 := (o (by decide)).trans feet.engine
  -- he has hold of the pole at `p`
  have hold {p : UInt8 × UInt8} (hp : p ∈ spots) (q : Known (stillOn p.1 p.2) z) (hy : z 0xCE = settled (y' 0xCE)) (s1 : e 0x789 ≤ 0x18) (s2 : p.1 = 0x67 → x 0x783 ≤ e 0x789) :
      Cling e ∧ e 0x86 = p.1 ∧ e 0xCE = settled (r 0xCE) := by
    have a86 : e 0x86 = p.1 := (o (by decide)).trans (one_of q (by simp [stillOn]))
    have ace : e 0xCE = settled (r 0xCE) := by rw [o (by decide), hy, ce]
    have hh := settled_ups h.height.1 h.height.2
    refine ⟨⟨five, task, fun d hd => ?_, ⟨p, hp, a86, (o (by decide)).trans (one_of q (by simp [stillOn]))⟩, by rw [ace]; exact ⟨hh.1, UInt8.le_trans hh.2 (by decide)⟩, s1,
      by rw [free (by decide), a86]; exact ⟨hx.run.1, s2⟩, by rw [edges.1, edges.2]; exact hx.edge, by rw [edges.1]; exact hx.screen, w, sky⟩, a86, ace⟩
    have b := hx.body d hd
    simp only [clingHis, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem ((o (by decide)).trans (one_of q (by simp [stillOn])))
    · exact one_mem ((o (by decide)).trans (one_of q (by simp [stillOn])))
    · exact one_mem ((o (by decide)).trans (one_of q (by simp [stillOn])))
    · exact one_mem ((o (by decide)).trans (one_of q (by simp [stillOn])))
    · exact one_mem ((o (by decide)).trans (one_of q (by simp [stillOn])))
    · dsimp only; rw [(o (by decide)).trans (one_of q (a := 0x490) (v := 0xFF) (by simp [stillOn]))]; decide
    · dsimp only at b ⊢; rw [free (by decide)]; exact b
    · dsimp only at b ⊢; rw [free (by decide)]; exact b
    · exact one_mem (last_size m).2.2
  have where_ {p : UInt8 × UInt8} (q : Known (clingPost p.1 p.2) y) : At5 y' p :=
    ⟨(o4 (by decide)).trans (one_of q (by simp [clingPost])), (o4 (by decide)).trans (one_of q (by simp [clingPost]))⟩
  have far : ∀ p ∈ spots, p.1 ≠ 0x6B := by decide
  rcases st.move with ⟨n0, t, p, hp, a5, q⟩ | ⟨z0, t, p, hp, a5, q⟩
  · -- he hangs
    have w5 := where_ q
    rcases feet.lands with ⟨p', hp', b5, q', hy⟩ | ⟨b5, _⟩
    · have e1 : e 0x789 = x 0x789 := t789.trans t
      have p1 : p'.1 = p.1 := b5.1.symm.trans w5.1
      obtain ⟨c, c86, cce⟩ := hold hp' q' hy (by rw [e1]; exact hx.side) (fun g => by rw [e1]; exact hx.run.2 (a5.1.trans (p1.symm.trans g)))
      exact ⟨tick, kept, cce, .hangs (by rw [← side]; exact n0) (e1.trans side) (c86.trans (p1.trans (a5.1.symm.trans x86))) c⟩
    · exact absurd (w5.1.symm.trans b5.1) (far p hp)
  · have w5 := where_ (p := (onward p.1, 2)) q
    have e1 : e 0x789 = 0x18 := t789.trans t
    have s0 : sideOf r = 0 := side.symm.trans z0
    rcases feet.lands with ⟨p', hp', b5, q', hy⟩ | ⟨b5, same, odd, one, vy, vf, land⟩
    · -- over to the other side
      have p1 : p'.1 = onward p.1 := b5.1.symm.trans w5.1
      have c : ∀ p ∈ spots, ∀ p' ∈ spots, p'.1 = onward p.1 → p.1 = 0x59 ∧ p'.1 = 0x67 := by decide
      obtain ⟨c1, c2⟩ := c p hp p' hp' p1
      obtain ⟨c, c86, cce⟩ := hold hp' q' hy (by rw [e1]; decide) (fun _ => by rw [e1]; exact hx.run.1)
      exact ⟨tick, kept, cce, .over s0 (x86.symm.trans (a5.1.trans c1)) (c86.trans c2) e1 c⟩
    · -- off
      have c : ∀ p ∈ spots, onward p.1 = 0x6B → p.1 = 0x67 := by decide
      have p67 : p.1 = 0x67 := c p hp (w5.1.symm.trans b5.1)
      have q : Known (clingPost 0x6B 2) y := by
        have : onward p.1 = 0x6B := w5.1.symm.trans b5.1
        rw [this] at q; exact q
      have low {a : UInt16} {v : UInt8} (ha : a ∈ ([0x57, 0x705, 0x6D, 0x86, 0x33, 0x3A1] : List UInt16)) (hv : (a, VS.set [v]) ∈ clingPost 0x6B 2) : e a = v := by
        have c : ∀ a ∈ ([0x57, 0x705, 0x6D, 0x86, 0x33, 0x3A1] : List UInt16), a ∈ poleAll ∧ a < 0x800 ∧ inRanges footRanges a = false := by decide
        obtain ⟨c1, c2, c3⟩ := c a ha
        exact (o c1).trans ((same a c2 c3).trans ((o4 c1).trans (one_of q hv)))
      have e57 : e 0x57 = 0 := low (by decide) (by simp [clingPost])
      have e6D : e 0x6D = 0x0C := low (by decide) (by simp [clingPost])
      have e86 : e 0x86 = 0x6B := low (by decide) (by simp [clingPost])
      have e9F : e 0x9F = 0 := (o (by decide)).trans vy
      have e433 : e 0x433 = 0 := (o (by decide)).trans vf
      obtain ⟨g1, g2, g3, g4, g5⟩ := onto_c (hc e) e6D e86 (by rw [edges.1, edges.2]; exact hx.edge) (low (by decide) (by simp [clingPost])) (by rw [edges.1]; exact hx.screen.1)
        (by rw [edges.1]; exact hx.screen.2)
      obtain ⟨v1, v2⟩ := pulls_rest _ (glob0 m).2.2.2
      have e1D : (e 0x1D = 2 ∧ e 0xCE = r 0xCE ∧ r 0xCE < 0xA0) ∨ (e 0x1D = 0 ∧ e 0xCE = 0xA0 ∧ ¬ r 0xCE < 0xA0) := by
        rw [o (a := 0x1D) (by decide), o (a := 0xCE) (by decide), ← ce]
        exact land
      have fl : floorAt e = 0xA0 := by unfold floorAt; rw [e86]; decide
      have run : e 0x783 = 0 := by
        have a := hx.run.2 (a5.1.trans p67)
        rw [z0] at a
        rw [free (by decide)]
        exact UInt8.le_antisymm a UInt8.zero_le
      refine ⟨tick, kept, ?_, .off s0 (x86.symm.trans (a5.1.trans p67)) (.of ⟨five, ⟨?_, g1, g2, by rw [e57]; decide, ⟨by rw [e9F, e433]; exact v2, ?_⟩⟩, task, by rw [o (by decide)]; exact odd, run,
        by rw [e57]; decide, by rw [g3]; decide, fun _ => ?_, by rw [g3]; decide⟩ ⟨g3, g4, g5⟩ w sky ((o (by decide)).trans one) ?_ (by rw [e9F, e433]; exact v1) ?_
        e9F e86 ⟨e57, low (by decide) (by simp [clingPost])⟩ (low (by decide) (by simp [clingPost])) e1
        fun h => e1D.elim (fun a => absurd (a.2.1.symm.trans h ▸ a.2.2) (by decide)) fun a => a.1)⟩
      · unfold settled; rcases e1D with ⟨_, b, c⟩ | ⟨_, b, c⟩
        · rw [ite_eq_left c]; exact b
        · rw [ite_eq_right c]; exact b
      · have := hx.body (0x70B, .set [0]) (by simp [clingHis])
        rw [free (by decide)]; simpa [VS.mem] using this
      · exact e1D.elim (fun a => .inr (.inr a.1)) fun a => .inl a.1
      · rename_i g; rw [g] at g4; exact absurd g4 (by decide)
      · exact e1D.elim (fun a => .inr a.1) fun a => .inl a.1
      · rw [fl]; rcases e1D with ⟨_, b, c⟩ | ⟨_, b, _⟩ <;> rw [b]
        · exact UInt8.le_of_lt c
        · decide

/-! ## The frame -/

/-- The world behind the collision: his page and pixel stay left of `$C6C`. -/
theorem Cling.scene (h : Cling r) (d : FreeDown poleHead5 r x) (st : ClingStep x y) (s4 : polePast5.Still y y') (feet : PoleFeet y' z) (s5 : polePast5.Still z s) :
    World s ∧ Known clearSky s := by
  obtain ⟨hx, -, -⟩ := h.down d
  have near : ∀ p ∈ spots, p.1 ≤ 0x6B := by decide
  have k {a : UInt16} (ha : a ∈ sceneCells ∨ a ∈ skyAt) : s a = x a := by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := pole_scene a ha
    exact (s5.1 a c2).trans ((feet.same a c3 c6).trans ((s4.1 a c2).trans (st.same a c3 c5)))
  have x86 : x 0x86 ≤ 0x6B := by obtain ⟨p, hp, a, _⟩ := hx.place; rw [a]; exact near p hp
  have s86 : s 0x86 ≤ 0x6B := by
    rw [s5.1 _ (by decide)]
    rcases feet.lands with ⟨p, hp, _, q, _⟩ | ⟨b5, same, _⟩
    · rw [one_of q (a := 0x86) (v := p.1) (by simp [stillOn])]; exact near p hp
    · rw [same _ (by decide) (by decide), b5.1]; decide
  exact ⟨hx.world.near (fun a ha => k (.inl ha)) x86 s86, fun d hd => by rw [k (.inr (sky_in d hd))]; exact hx.sky d hd⟩

/-- **One frame on the pole with `$0E` = 5, at any height.** -/
theorem cling_frame {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : Cling c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Clung c.p.ram r) c' := by
  have joy : c.p.ram 0x70B = 0 := one_of h.body (by simp [clingHis])
  have needs : Needs2 poleHead5 poleHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    refine ⟨fun e => (by cases e), fun x s3 => ⟨(h.down (.of pole5_watches (s.trans s') down s3)).1, fun y w => ⟨fun e => (by cases e), fun p s4 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
    exact ((h.down (.of pole5_watches (s.trans s') down s3)).1.loosed w).same s4
  have x := pole5_kinds.route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | hd | rfl | rfl
        · exact one_mem h.engine
        · exact coins d hd
        · exact one_mem joy
        · exact one_mem h.task
      · exact h.world.idle d hd
    · exact h.map d hd
  · obtain ⟨x, y, y', z, d, st, s4, feet, s5⟩ := pole_through t
    have w := (h.scene d st s4 feet s5).1
    refine ⟨fun e => (by cases e), fun a st => ⟨?_, fun _ _ => trivial⟩⟩
    exact w.count.keep (fun a ha => st.1 a (clear_kept.2.2 _ (List.mem_append_left _ (List.mem_append_right _ ha)))) (st.1 _ (clear_kept.2.2 _ (by simp [wayHeld])))
      (st.1 _ (clear_kept.1 _ (by decide)).1)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  · have st := (pole_halt t).1
    have own : ∀ a ∈ poleAll, c'.p.ram a = c.p.ram a := fun a ha => st a (pole_cells a ha).1
    refine .paused own (h.move (fun a ha _ _ => ?_) (fun a ha => st a (pole_scene a ha).1) (by rw [own _ (by decide)]; exact h.side)
      (by rw [own 0x783 (by decide), own 0x86 (by decide), own 0x789 (by decide)]; exact h.run))
    by_cases t : a = 0x746
    · rw [t]; exact st _ (by decide)
    · exact own a (List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.2 ⟨ha, by simpa using t⟩)))
  · obtain ⟨x, y, y', z, d, st, s4, feet, s5⟩ := pole_through t
    obtain ⟨w, m⟩ := h.scene d st s4 feet s5
    obtain ⟨held, we, me⟩ := clear_keeps w m t'
    have lock := tail_lock t'
    have all : ∀ a ∈ poleAll, c'.p.ram a = z a := fun a ha => by
      obtain ⟨_, c2, _, c4⟩ := pole_cells a ha
      refine Eq.trans ?_ (s5.1 a c2)
      rcases c4 with c | c | rfl
      · exact held a (.inl c)
      · exact held a (.inr c)
      · exact lock
    obtain ⟨g1, g2, g3, g4⟩ := h.moves d st s4 feet e.ram.1.mem all ((held _ (.inr (by decide))).trans (clear_knows k)) we me
    exact .moved g1 g2 g3 g4
end

#print axioms cling_frame
end Smb.Level.Surface.Home
