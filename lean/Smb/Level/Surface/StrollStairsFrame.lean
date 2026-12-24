import Smb.Level.Surface.StrollStairsHang
import Smb.Level.Surface.StrollLow
import Smb.Level.Surface.StrollStairsSlots

/-!
# A low grab with the screen's left edge from `$B67` to `$B6A`, counted

`back_frame`: a frame on the pole or in the stairs. `back_leg`: 124 moves of `$77F` in which `$0E` is 5 and `$746` is 0: with the edge at `$B67` 24 on the pole and 100 in the stairs and
behind them, otherwise 48 on the pole and 76 in the stairs. `TailOk` are the checks of the second half (`StrollStairsTail`), which take long and are put in in `StrollStairsDoor`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Stride
open Smb.Bound.Sweep (Aligned)
open Map (Known)
open Smb.Exec.Launch
open Smb.Bound.SpeedLink (HC hc)

variable {r e s x y z q : Ram} {l n : Nat}

def backHeadJs : List (Station last) := [(.must, pauseJoint last last_limits, backHead), (.gate, masterJ, backHead), (.must, backJoint, backPast)]
def backTailJs : List (Station last) := [(.must, nearJ, backTail)]

/-- With the loop over the enemies as a cut (`StrollStairsSlots`). -/
def loopTailJs (T : TailOk) : List (Station last) := (.must, T.loop.joint 0xAF03, backTail) :: backTailJs

theorem back_kinds (T : TailOk) : last.Kinds backWatch stBack (0xAEF6, lastBack) backHead backHeadJs backTail (loopTailJs T) where
  start := back_start
  gate := ⟨_, back_gate⟩
  head := ⟨_, back_head⟩
  tail := ⟨_, T.rest⟩
  within := back_within
  ext := Area.routine last_loader
  low := last_low

/-! ## The lists -/

theorem back_watches : Watches backHead := by
  have : (([0x747, 0x77F, 0x783, 0x789] : List UInt16).all fun a => backHead.held.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

/-- All that is followed of him and of the screen, besides the timers and `$746`. -/
def backOwn : List UInt16 := inOwn ++ [0xB5, 0x70B, 0x723, 0x71A, 0x71B, 0x71C, 0x71D, 0x0E, 0x759]
def backClock : List UInt16 := [0x747, 0x77F, 0x783, 0x789]

theorem back_cells : ∀ a, a ∈ backOwn ∨ a ∈ backClock ∨ a ∈ stairsAt ∨ a ∈ skyAt →
    a ∈ backHead.held ∧ a ∈ backPast.held ∧ a ∈ backTail.held ∧ a < 0x800 ∧ inRanges nearRanges a = false ∧ (a ∈ backClock ∨ inRanges masterRanges a = false) := by
  have h : ((backOwn ++ (backClock ++ (stairsAt ++ skyAt))).all fun a => backHead.held.contains a && backPast.held.contains a && backTail.held.contains a && decide (a < 0x800) &&
      !inRanges nearRanges a && (backClock.contains a || !inRanges masterRanges a)) = true := by native_decide
  intro a ha
  simpa [and_assoc] using List.all_eq_true.1 h a (by simpa [or_assoc] using ha)
theorem back_scene : ∀ a, a ∈ sceneCells ∨ a = 0x746 → a ∈ backHead.held ∧ a < 0x800 ∧ inRanges masterRanges a = false := by
  have h : ((sceneCells ++ [0x746]).all fun a => backHead.held.contains a && decide (a < 0x800) && !inRanges masterRanges a) = true := by native_decide
  intro a ha
  simpa [and_assoc] using List.all_eq_true.1 h a (by simpa using ha)
theorem back_way : (∀ a ∈ sceneCells, a ∈ backPast.held) ∧ ∀ a ∈ wayHeld, a ∈ backTail.held := by
  have h : ((sceneCells.all fun a => backPast.held.contains a) && wayHeld.all fun a => backTail.held.contains a) = true := by native_decide
  simpa using h
theorem back_clock : ∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), a < 0x800 ∧ inRanges backAll a = false := by decide
theorem near_idle : (idle.all fun d => decide (d.1 < 0x800) && !inRanges nearRanges d.1) = true := by native_decide
theorem near_way : (way.all fun d => decide (d.1 < 0x800) && !inRanges nearRanges d.1) = true := by native_decide

theorem back_knows (k : Knows lastBack s) : s 0x746 = 0 := by
  obtain ⟨b, hb, k⟩ := k
  have in_ : (lastBack.all fun b => b.cells.any fun d => d.1 == 0x746 && allBytes.all fun u => !d.2.mem u || u == 0) = true := by native_decide
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 in_ b hb)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  have m := k d hd
  rw [e.1] at m
  have := List.all_eq_true.1 e.2 (s 0x746) (Abs.mem_allBytes _)
  simpa [m] using this

/-! ## The frame -/

/-- **What a movement on the pole does**, from frame to frame. -/
inductive HangMove (l : Nat) (r e : Ram) : Prop
  | stays : sideOf r ≠ 0 → e 0x789 = sideOf r → e 0x86 = r 0x86 → Hangs l e → HangMove l r e
  | over : sideOf r = 0 → r 0x86 = 0x59 → l ≠ 0x67 → e 0x86 = 0x67 → e 0x789 = 0x18 → Hangs l e → HangMove l r e
  | gone : sideOf r = 0 → (r 0x86 = 0x67 ∨ l = 0x67) → Inside l 0 e → HangMove l r e

inductive Backed (l : Nat) (r e : Ram) : Prop
  | paused : (∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), e a = r a) → Backstage l e → (Hangs l r → Hangs l e ∧ e 0x789 = r 0x789 ∧ e 0x86 = r 0x86) → (∀ n, Inside l n r → Inside l n e) → Backed l r e
  | moved : MasterTick r e → e 0x759 = r 0x759 → Backstage l e → (Hangs l r → HangMove l r e) → (∀ n, n < inTime l → Inside l n r → Inside l (n + 1) e) → Backed l r e

section
attribute [local irreducible] last clearSky clearMap way loaderCells skyAt stairsMap stairsAt

/-- In front of his routine. -/
theorem Backstage.down (h : Backstage l r) (d : FreeDown backHead r x) :
    Backstage l x ∧ x 0x789 = sideOf r ∧ (Hangs l r → Hangs l x ∧ x 0x86 = r 0x86) ∧ ∀ n, Inside l n r → Inside l n x := by
  have o {a : UInt16} (ha : a ∈ backOwn) (n : a ∉ backClock) : x a = r a := by
    obtain ⟨c1, _, _, c4, _, c6⟩ := back_cells a (.inl ha)
    exact d.same a c1 c4 (c6.resolve_left n)
  have w {a : UInt16} (ha : a ∈ sceneCells ∨ a = 0x746) : x a = r a := d.same a (back_scene a ha).1 (back_scene a ha).2.1 (back_scene a ha).2.2
  have far : ∀ a, a ∈ skyAt ∨ a ∈ stairsAt → a ∉ backClock := by
    have : ((skyAt ++ stairsAt).all fun a => !backClock.contains a) = true := by native_decide
    intro a ha; simpa using List.all_eq_true.1 this a (by simpa using ha)
  have v {a : UInt16} (ha : a ∈ skyAt ∨ a ∈ stairsAt) : x a = r a := by
    obtain ⟨c1, _, _, c4, _, c6⟩ := back_cells a (.inr (.inr (ha.elim .inr .inl)))
    exact d.same a c1 c4 (c6.resolve_left (far a ha))
  have clock : x 0x789 = sideOf r ∧ (r 0x783 ≤ r 0x789 → x 0x783 ≤ x 0x789) ∧ (r 0x789 ≤ 0x18 → x 0x789 ≤ 0x18) ∧ (r 0x783 = 0 → x 0x783 = 0) := by
    unfold sideOf
    rcases d.side with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · rw [ite_eq_left a]
      exact ⟨c, fun h => by rw [b, c]; exact lower_mono _ _ h, fun h => by rw [c]; exact lower_le h, fun h => by rw [b, h]; decide⟩
    · rw [ite_eq_right (by intro t; revert a t; generalize r 0x747 = u; intro a t; bv_decide)]
      exact ⟨c, fun h => by rw [b, c]; exact h, fun h => by rw [c]; exact h, fun h => by rw [b]; exact h⟩
  have own (a : UInt16) (ha : a ∈ inOwn) : x a = r a := o (List.mem_append_left _ ha) (by revert ha; revert a; decide)
  refine ⟨h.same (fun a ha => ?_) (fun a ha => ha.elim (fun k => w (.inl k)) fun k => v (.inl k)) fun a ha => v (.inr ha), clock.1,
    fun g => ⟨g.same own (clock.2.2.1 g.side) (clock.2.1 g.run), own _ (by decide)⟩, fun n g => g.same own (clock.2.2.2 g.run)⟩
  by_cases t : a = 0x746
  · exact w (.inr t)
  · exact o (by revert ha t; revert a; decide) (by clear t; revert ha; revert a; decide)

theorem back_through (t : Trip false true backHead (effs2 backHeadJs) r s) : ∃ x z, FreeDown backHead r x ∧ BackStep x z ∧ backPast.Still z s := by
  obtain ⟨a, b, s1, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s2, down, t⟩
  · cases t.1
  · cases t.2.1
  obtain ⟨x, z, s3, st, t⟩ := t.must
  exact ⟨x, z, .of back_watches (s1.trans s2) down s3, st, t.2⟩

theorem back_halt (t : Trip true false backHead (effs2 backHeadJs) r e) : backHead.Still r e := by
  obtain ⟨a, b, s, k, t⟩ := t.must
  have k : b = a := k
  subst k
  rcases t with t | t | ⟨p, d, s', down, t⟩
  · cases t.1
  · exact s.trans t.2.2
  obtain ⟨x, y, s3, _, t⟩ := t.must
  cases t.1

/-- **The second half.** -/
theorem back_keeps (h : Around s) (st : Known stairsMap s) (lo : Loads 479 0 s) (t : Trip true true backTail (effs2 backTailJs) s e) :
    (∀ a, a ∈ backOwn ∨ a ∈ backClock → e a = s a) ∧ Around e ∧ Known stairsMap e ∧ Loads 479 0 e := by
  obtain ⟨u, v, s1, j, t⟩ := t.must
  have j : NearStep u v := j
  have s2 : backTail.Still v e := t.2
  have k1 : ∀ a ∈ wayHeld, u a = s a := fun a ha => s1.1 a (back_way.2 a ha)
  have k2 : ∀ a ∈ wayHeld, e a = v a := fun a ha => s2.1 a (back_way.2 a ha)
  have through {a : UInt16} (ha : a ∈ backOwn ∨ a ∈ backClock ∨ a ∈ stairsAt ∨ a ∈ skyAt) : e a = s a := by
    obtain ⟨_, _, c, l, n, _⟩ := back_cells a ha
    exact (s2.1 a c).trans ((j.same a l n).trans (s1.1 a c))
  have spare {l : Cells} (h : (l.all fun d => decide (d.1 < 0x800) && !inRanges nearRanges d.1) = true) : ∀ d ∈ l, v d.1 = u d.1 := by
    intro d hd
    have := List.all_eq_true.1 h d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    exact j.same _ this.1 this.2
  have load {a : UInt16} (ha : a ∈ loaderCells) : a ∈ wayHeld := List.mem_append_left _ (List.mem_append_right _ ha)
  refine ⟨fun a ha => through (ha.elim .inl fun k => .inr (.inl k)), ⟨?_, ?_, fun d hd => ?_⟩, stairs_same st fun a ha => through (.inr (.inr (.inl ha))), ?_⟩
  · intro d hd
    rcases List.mem_append.1 (show d ∈ ([(0x26, .set [0]), (0x27, .set [0])] : Cells) ++ [(0x3EC, .set [0]), (0x3ED, .set [0])] from hd) with hd' | hd'
    · have x1 : d.2.mem (u d.1) = true := loose_mem s1.2 hd' (h.idle d hd)
      have x2 : d.2.mem (v d.1) = true := by rw [spare near_idle d hd]; exact x1
      exact loose_mem s2.2 hd' x2
    · have c : d.1 ∈ wayHeld := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl <;> simp [wayHeld]
      rw [k2 _ c, spare near_idle d hd, k1 _ c]; exact h.idle d hd
  · refine way_same (r := v) (fun d hd => ?_) k2
    rw [spare near_way d hd]
    exact way_same h.way k1 d hd
  · rw [through (.inr (.inr (.inr (sky_in d hd))))]; exact h.sky d hd
  · exact j.goes.same (fun a ha => k2 a (load ha)) (k2 _ (by simp [wayHeld])) (by omega)

/-- `$746` too. -/
theorem back_task (t : Trip true true backTail (effs2 backTailJs) s e) (z : s 0x746 = 0) : e 0x746 = 0 := by
  obtain ⟨u, v, s1, j, t⟩ := t.must
  have j : NearStep u v := j
  have s2 : backTail.Still v e := t.2
  have m : (0x746 : UInt16) ∈ backTail.held := List.contains_iff_mem.1 (by native_decide : backTail.held.contains 0x746 = true)
  exact (s2.1 _ m).trans ((j.same _ (by decide) (by native_decide)).trans ((s1.1 _ m).trans z))

/-- **One frame**, on the pole or in the stairs. -/
theorem back_frame (T : TailOk) {c : Plan.Core} (he : Entry last.Between c) (coins : Known slotCells c.p.ram) (h : Somewhere l c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry (fun r => last.Between r ∧ Backed l c.p.ram r) c' := by
  obtain ⟨sc, way_⟩ := h
  have front {x : Ram} (d : FreeDown backHead c.p.ram x) : Somewhere l x := by
    obtain ⟨a, _, b, c⟩ := sc.down d
    exact ⟨a, way_.imp (fun g => (b g).1) fun ⟨n, hn, g⟩ => ⟨n, hn, c n g⟩⟩
  have needs : Needs2 backHead backHeadJs c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s => ⟨trivial, fun b e => ?_⟩⟩
    have e : b = a := e
    subst e
    refine ⟨fun e => (by cases e), fun p s' => ⟨trivial, fun d down => ?_⟩⟩
    exact ⟨fun e => (by cases e), fun x s3 => ⟨⟨l, front (.of back_watches (s.trans s') down s3)⟩, fun _ _ => trivial⟩⟩
  -- behind the first half
  have half {s : Ram} (t : Trip false true backHead (effs2 backHeadJs) c.p.ram s) : ∃ x z, FreeDown backHead c.p.ram x ∧ BackStep x z ∧ backPast.Still z s ∧ Backstage l z ∧
      Around s ∧ Known stairsMap s ∧ Loads 479 0 s := by
    obtain ⟨x, z, d, st, s2⟩ := back_through t
    have g := st.stage l (front d)
    have w {a : UInt16} (ha : a ∈ sceneCells) : s a = z a := s2.1 a (back_way.1 a ha)
    have v {a : UInt16} (ha : a ∈ backOwn ∨ a ∈ backClock ∨ a ∈ stairsAt ∨ a ∈ skyAt) : s a = z a := s2.1 a (back_cells a ha).2.1
    exact ⟨x, z, d, st, s2, g, g.around.same fun a ha => ha.elim (fun k => w k) fun k => v (.inr (.inr (.inr k))), stairs_same g.stairs fun a ha => v (.inr (.inr (.inl ha))),
      g.load.same (fun a ha => w (loader_in ha)) (w due_in) (by omega)⟩
  have x := (back_kinds T).route he (fun d hd => ?_) needs fun s _ _ t => ?_
  rotate_left
  · have hd : d ∈ stStroll ++ idle ++ clearMap ++ stairsMap := hd
    rcases List.mem_append.1 hd with hd | hd
    · rcases List.mem_append.1 hd with hd | hd
      · rcases List.mem_append.1 hd with hd | hd
        · simp only [stStroll, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | hd | rfl | rfl
          · exact one_mem sc.engine
          · exact coins d hd
          · exact one_mem sc.size
          · exact one_mem sc.task
        · exact sc.around.idle d hd
      · exact sc.around.map d hd
    · exact sc.stairs d hd
  · obtain ⟨_, _, _, _, _, _, _, _, lo⟩ := half t
    refine ⟨fun e => (by cases e), fun _ s1 => ⟨trivial, fun _ s2 => ⟨fun e => (by cases e), fun a s3 => ⟨?_, fun _ _ => trivial⟩⟩⟩⟩
    have st := (s1.trans s2).trans s3
    have w {a' : UInt16} (ha : a' ∈ wayHeld) : a a' = s a' := st.1 a' (back_way.2 _ ha)
    exact lo.same (fun a' ha => w (List.mem_append_left _ (List.mem_append_right _ ha))) (w (by simp [wayHeld])) (by omega)
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  refine ⟨n1, { e with ram := ⟨e.ram.1, ?_⟩ }⟩
  rcases e.ram.2 with t | ⟨s1, k, t, t'⟩
  rotate_left
  replace t' := Trip.skip t'
  rotate_left
  · have st := (back_halt t).1
    have v {a : UInt16} (ha : a ∈ backOwn ∨ a ∈ backClock ∨ a ∈ stairsAt ∨ a ∈ skyAt) : c'.p.ram a = c.p.ram a := st a (back_cells a ha).1
    have own (a : UInt16) (ha : a ∈ inOwn) : c'.p.ram a = c.p.ram a := v (.inl (List.mem_append_left _ ha))
    have k9 : c'.p.ram 0x789 = c.p.ram 0x789 := v (.inr (.inl (by decide)))
    have k3 : c'.p.ram 0x783 = c.p.ram 0x783 := v (.inr (.inl (by decide)))
    refine .paused (fun a ha => v ((by decide : ∀ a ∈ ([0x747, 0x77F, 0x759] : List UInt16), a ∈ backOwn ∨ a ∈ backClock) a ha |>.elim .inl fun k => .inr (.inl k))) (sc.same (fun a ha => ?_) (fun a ha => ha.elim (fun k => st a (back_scene a (.inl k)).1) fun k => v (.inr (.inr (.inr k))))
      fun a ha => v (.inr (.inr (.inl ha)))) (fun g => ⟨g.same own (by rw [k9]; exact g.side) (by rw [k9, k3]; exact g.run), k9, own _ (by decide)⟩) fun n g => g.same own (k3.trans g.run)
    by_cases t : a = 0x746
    · exact st a (back_scene a (.inr t)).1
    · exact v (.inl (by revert ha t; revert a; decide))
  · obtain ⟨x, z, d, st, s2, g, ar, sm, lo⟩ := half t
    obtain ⟨kp, ar', sm', lo'⟩ := back_keeps ar sm lo t'
    obtain ⟨hx, side, hang, walk⟩ := sc.down d
    have o {a : UInt16} (ha : a ∈ backOwn ∨ a ∈ backClock) : c'.p.ram a = z a := (kp a ha).trans (s2.1 a (back_cells a (ha.elim .inl fun k => .inr (.inl k))).2.1)
    have own (a : UInt16) (ha : a ∈ inOwn) : c'.p.ram a = z a := o (.inl (List.mem_append_left _ ha))
    have k9 : c'.p.ram 0x789 = z 0x789 := o (.inr (by decide))
    have k3 : c'.p.ram 0x783 = z 0x783 := o (.inr (by decide))
    have clock {a : UInt16} (ha : a ∈ ([0x747, 0x77F, 0x759] : List UInt16)) : c'.p.ram a = x a :=
      (o (by revert ha; revert a; decide)).trans (st.same a (back_clock a ha).1 (back_clock a ha).2)
    have tick : MasterTick c.p.ram c'.p.ram := by
      have k7 := clock (a := 0x747) (by decide); have k9 := clock (a := 0x77F) (by decide)
      cases d.tick with
      | runs h1 h2 h3 => exact .runs h1 (k7.trans h2) (k9.trans h3)
      | stands h1 h2 h3 => exact .stands h1 (k7.trans h2) (k9.trans h3)
    have stage : Backstage l c'.p.ram :=
      ⟨(o (.inl (by decide))).trans g.engine, back_task t' (back_knows k), (o (.inl (by decide))).trans g.one, (o (.inl (by decide))).trans g.size,
        by rw [o (.inl (by decide))]; exact g.lock, ⟨g.screen.1, edge_same g.screen.2 fun a ha => o (.inl (by revert ha; revert a; decide))⟩, ar', sm', lo'⟩
    have hang' {z' : Ram} (hz : z' = z) (w : Hangs l z') : Hangs l c'.p.ram := by
      subst hz; exact w.same own (by rw [k9]; exact w.side) (by rw [k9, k3]; exact w.run)
    refine .moved tick ((clock (by decide)).trans (d.same _ (back_cells _ (.inl (by decide))).1 (by decide) (by decide))) stage (fun w => ?_) fun n hn w =>
      (st.walk l n hx hn (walk n w)).same own (k3.trans (st.walk l n hx hn (walk n w)).run)
    obtain ⟨w', x86⟩ := hang w
    cases st.hang l hx w' with
    | stays a b c d => exact .stays (by rw [← side]; exact a) (k9.trans (b.trans side)) ((own _ (by decide)).trans (c.trans x86)) (hang' rfl d)
    | over a b c d e f => exact .over (side.symm.trans a) (x86.symm.trans b) c ((own _ (by decide)).trans d) (k9.trans e) (hang' rfl f)
    | gone a b c => exact .gone (side.symm.trans a) (b.imp_left fun b => x86.symm.trans b) (c.same own (k3.trans c.run))
end

/-! ## The leg -/

/-- The moves on the pole. -/
def backPole (l : Nat) : Nat := if l = 0x67 then 24 else 48
/-- What is left of them. -/
def backTogo (l : Nat) (r : Ram) : Nat := (if r 0x86 = 0x59 ∧ l ≠ 0x67 then 24 else 0) + max 1 (r 0x789).toNat

/-- `i` moves of `$77F` behind the grab, at the least. -/
structure BackAt (l i : Nat) (c : Plan.Core) : Prop where
  entry : Entry last.Between c
  aligned : Aligned c
  untouched : Untouched c.p.ram
  up : c.p.ram 0x759 = 0
  free : c.p.ram 0x747 = 0
  stage : Backstage l c.p.ram
  way_ : (Hangs l c.p.ram ∧ backPole l ≤ i + backTogo l c.p.ram) ∨ ∃ n, backPole l + n ≤ i ∧ Inside l n c.p.ram

theorem BackAt.door {c : Plan.Core} {i : Nat} (h : BackAt l i c) : Unit.Door c := ⟨h.entry, h.aligned, h.up, h.stage.engine, h.free, h.untouched⟩
theorem back_total (l : Nat) : backPole l + inTime l = 124 := by unfold backPole inTime; split <;> rfl

section
attribute [local irreducible] last poleMap way loaderCells highRows slidMap sizes counts locks heights slidStays clearSky farSky stairsMap stairsAt

theorem BackAt.next (T : TailOk) {i : Nat} (hi : i < 124) {c : Plan.Core} (h : BackAt l i c) {N E q : Nat} (ph : Phased N E q c.p.ram) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ count c'.p.ram = count c.p.ram ∧
      ((BackAt l i c' ∧ Phased N E (q + 1) c'.p.ram) ∨ (BackAt l (i + 1) c' ∧ Phased (N + 1) E (q + 1) c'.p.ram)) := by
  have en := Area.ending_entry last_fits h.entry h.untouched.timer.toTimed
  have coins : Known slotCells c.p.ram := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact slotBound_mem.2 ((clock_mem (passing_mem.1 en.ram.mem)).slots a ha)
  have total := back_total l
  have some_ : Somewhere l c.p.ram := ⟨h.stage, h.way_.imp (·.1) fun ⟨n, a, g⟩ => ⟨n, by omega, g⟩⟩
  have x := back_frame T h.entry coins some_
  have v := Unit.Area.walks last_fits h.entry h.untouched h.free h.stage.engine ph.small
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  obtain ⟨_, ⟨st, _⟩ | o⟩ := v.2 n c' t
  rotate_left
  · exact (o.ram.task_ne e.ram.1.mem.base.2.1).elim
  have e' : Entry last.Between c' := { e with ram := e.ram.1 }
  have al : Aligned c' := e'.aligned x.1 t (by simpa [VS.mem] using VS.sub_sound last_flags (e.ram.1.mem.glob 0x1FD))
  refine ⟨n1, Unit.count_of st.digits, ?_⟩
  cases e.ram.2 with
  | paused k s hang ins =>
    obtain ⟨m, h1, h2, h3⟩ := ph
    refine .inl ⟨⟨e', al, st.untouched s.task, (k _ (by decide)).trans h.up, (k _ (by decide)).trans h.free, s, ?_⟩, m, h1, by omega, (k _ (by decide)).trans h3⟩
    rcases h.way_ with ⟨g, le⟩ | ⟨n, le, g⟩
    · obtain ⟨g', a, b⟩ := hang g
      exact .inl ⟨g', by unfold backTogo at le ⊢; rw [a, b]; exact le⟩
    · exact .inr ⟨n, le, ins n g⟩
  | moved tick up s hang ins =>
    obtain ⟨z7, p7⟩ := tick.of_zero h.free
    have ph' : Phased (N + 1) E (q + 1) c'.p.ram := (ph.moved (r' := c'.p.ram) (by rw [p7, phaseTick_eq ph.small]) 0).mono (by omega) (by omega)
    refine .inr ⟨⟨e', al, st.untouched s.task, up.trans h.up, z7, s, ?_⟩, ph'⟩
    rcases h.way_ with ⟨g, le⟩ | ⟨n, le, g⟩
    rotate_left
    · exact .inr ⟨n + 1, by omega, ins n (by omega) g⟩
    have so : (sideOf c.p.ram).toNat = (c.p.ram 0x789).toNat - 1 := by
      unfold sideOf; rw [h.free, ite_eq_left (by decide)]; exact lower_nat _ (Play.mem_allBytes _)
    have zero (z : sideOf c.p.ram = 0) : max 1 (c.p.ram 0x789).toNat = 1 := by
      rw [z] at so; have : (0 : UInt8).toNat = 0 := rfl
      omega
    unfold backTogo at le
    cases hang g with
    | stays a b d g' =>
      refine .inl ⟨g', ?_⟩
      have : (sideOf c.p.ram).toNat ≠ 0 := fun z => a (UInt8.toNat_inj.1 z)
      unfold backTogo; rw [d, b]; omega
    | over a b d f k g' =>
      refine .inl ⟨g', ?_⟩
      rw [zero a, ite_eq_left ⟨b, d⟩] at le
      unfold backTogo; rw [f, k]
      have : (if (0x67 : UInt8) = 0x59 ∧ l ≠ 0x67 then 24 else 0) + max 1 (0x18 : UInt8).toNat = 24 := by rw [ite_eq_right (fun h => absurd h.1 (by decide))]; rfl
      omega
    | gone a b g' =>
      refine .inr ⟨0, ?_, g'⟩
      have here : ¬ (c.p.ram 0x86 = 0x59 ∧ l ≠ 0x67) := by
        rintro ⟨u, w⟩
        rcases b with b | b
        · rw [b] at u; exact absurd u (by decide)
        · exact w b
      rw [zero a, ite_eq_right here] at le
      omega

/-- **124 moves of `$77F`** in which `$0E` = 5 and `$746` = 0. -/
theorem back_leg (T : TailOk) (l N E m : Nat) : Leg oneOne 1910 (fun q c => BackAt l 0 c ∧ m ≤ count c.p.ram ∧ Phased N E q c.p.ram)
    fun q c => Unit.Door c ∧ m ≤ count c.p.ram ∧ Phased (N + 124) E q c.p.ram := by
  refine Leg.of_inv (fun q c => ∃ i, i < 124 ∧ BackAt l i c ∧ m ≤ count c.p.ram ∧ Phased (N + i) E q c.p.ram)
    (fun q c h => ⟨0, by decide, h⟩) (fun q c _ ⟨i, hi, h, _, ph⟩ => (h.next T hi ph).1) ?_
  rintro q c n c' _ ⟨i, hi, h, hk, ph⟩ t _
  obtain ⟨rfl, ct, ⟨h', ph'⟩ | ⟨h', ph'⟩⟩ := (h.next T hi ph).2 n c' t
  · exact .inl ⟨i, hi, h', by rw [ct]; exact hk, ph'⟩
  · by_cases g : i + 1 < 124
    · exact .inl ⟨i + 1, g, h', by rw [ct]; exact hk, ph'⟩
    · exact .inr ⟨h'.door, by rw [ct]; exact hk, ph'.mono (by omega) (by omega)⟩

/-! ## From the grab -/

theorem back_c (a : HC) (e : a.R = a.L + 255) (lo : 0xB67 ≤ a.L) (hi : a.L ≤ 0xB6A) : a.lp = 0x0B ∧ a.rp = 0x0C ∧ 0x67 ≤ a.lx ∧ a.lx ≤ 0x6A ∧ a.rx = a.lx - 1 := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.R, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

theorem back_edges (e : (hc r).R = (hc r).L + 255) (lo : 0xB67 ≤ (hc r).L) (hi : (hc r).L ≤ 0xB6A) : ∃ l, l ∈ backEdges ∧ Known (heldEdge l) r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := back_c _ e lo hi
  have all : ∀ u ∈ allBytes, 0x67 ≤ u → u ≤ 0x6A → u.toNat ∈ backEdges ∧ u.toNat.toUInt8 = u ∧ (u.toNat - 1).toUInt8 = u - 1 := by native_decide
  obtain ⟨a, b, c⟩ := all _ (Play.mem_allBytes (r 0x71C)) h3 h4
  refine ⟨_, a, fun d hd => ?_⟩
  simp only [heldEdge, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact one_mem h1
  · exact one_mem h2
  · exact one_mem b.symm
  · exact one_mem (Eq.trans h5 c.symm)

/-- **Why the edge is not further left behind a grab.** In front of the collision his routine has him less than 240 pixels from the screen's left edge, and the pole takes hold of him from
pixel `$C56` on (`HandleClimbing` looks at the low digit of his pixel). -/
theorem grab_rim (a : HC) (far : a.D < 0xF0) (lo : 0xC56 ≤ a.P) (hi : a.P < 0xD00) : 0xB67 ≤ a.L := by
  obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
  simp only [HC.L, HC.P, HC.D, Smb.Bound.SpeedLink.pos16] at *
  bv_decide

/-- **A low grab with the screen's left edge from `$B67` to `$B6A`.** `stairs` and `lead` are what is asked for besides `LowAny`: the tiles of the stairs, and that the loader is at most 384 pixels
ahead of the screen (then it has not drawn over them). -/
structure LowBack (c : Plan.Core) : Prop where
  grab : LowAny c
  edge : (hc c.p.ram).R = (hc c.p.ram).L + 255
  screen : 0xB67 ≤ (hc c.p.ram).L ∧ (hc c.p.ram).L ≤ 0xB6A
  stairs : Known stairsMap c.p.ram
  lead : Lead 384 c.p.ram

theorem LowBack.start {c : Plan.Core} (h : LowBack c) : ∃ l, BackAt l 0 c := by
  have g := h.grab
  obtain ⟨l, hl, e⟩ := back_edges h.edge h.screen.1 h.screen.2
  have a {i : UInt16} {v : UInt8} (m : (i, VS.set [v]) ∈ autos) : c.p.ram i = v := one_of g.auto m
  have load : Loads 647 0 c.p.ram := by
    have w := g.world.count.2
    rwa [g.place, show (0x59 : UInt8).toNat - 0x6B = 0 from rfl] at w
  have spot : (l, ((0x59, 1) : UInt8 × UInt8)) ∈ backSpots := (by native_decide : ∀ l ∈ backEdges, (l, ((0x59, 1) : UInt8 × UInt8)) ∈ backSpots) l hl
  refine ⟨l, g.entry, g.aligned, g.untouched, g.up, a (by simp), ⟨a (by simp), a (by simp), g.one, a (by simp), g.lock, ⟨hl, e⟩, ⟨g.world.idle, g.world.way, g.sky⟩, h.stairs,
    loads_of_lead load h.lead h.screen.2⟩, .inl ⟨⟨g.climbs, g.rest, g.hold, g.page, ⟨_, spot, g.place, g.face⟩, g.height, by rw [g.wait]; decide, by rw [g.wait]; exact g.run, ?_⟩, ?_⟩⟩
  · exact (by decide : ∀ v ∈ ([0, 1, 2, 3] : List UInt8), v ∈ dirs) _ g.dir
  · unfold backTogo backPole; rw [g.place, g.wait]
    by_cases t : l = 0x67
    · rw [ite_eq_left t]; exact Nat.le_trans (by decide) (Nat.le_trans (Nat.le_max_right 1 _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
    · rw [ite_eq_right t, ite_eq_left ⟨rfl, t⟩]; decide
end
end Smb.Level.Surface.Home
