import Smb.Level.Surface.UnitClose
import Smb.Level.Play.EndingPhaseEnd
import Smb.Level.Surface.UnitSlideFrame
import Smb.Level.Surface.UnitStandFrame

/-!
# From the grab until `$746` leaves 0 the digits stand still

`Area.slides` (`$0E` = 4) and `Area.walks` (`$0E` = 5) are one frame that starts `Untouched`, with `$747` = 0: it leaves the digits alone, it moves `$77F` or is paused, and behind
it he is `Untouched` again as long as `$746` is 0. `Area.stands` is both, and `Area.stands_phased` the same for `Phased`, as `ToDoor` counts.
Nothing here is about his place. So `$0E` may be 2, 3 or 6 behind the frame as far as these theorems know: a pipe, or a fall out of the level.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

/-- What the loop leaves of the cells followed. -/
def pastLoop : List UInt16 := [0x747, 0x0E, 0x746] ++ digitCells

theorem loop_read {w : Follow} {js : List (Joint passing × Follow)} {r r' : Ram} (small : r 0x77F ≤ 0x14)
    (t : Trail resting (effsOf ((sortJoint, resting) :: (pauseJoint passing passing_limits, resting) :: (loopJoint, w) :: js)) r r') :
    (∀ a ∈ ruhe, r' a = r a) ∨ ∃ b, b 0x77F = phaseDown (r 0x77F) ∧ (∀ i ∈ pastLoop, b i = r i) ∧ Trail w (effsOf js) b r' := by
  rcases t with t | ⟨a, b, s, e, t⟩
  · exact .inl t.1
  have e : b = a := e
  subst e
  rcases t with t | ⟨a, b', s', e, t⟩
  · exact .inl fun i hi => (t.1 i hi).trans (s.1 i hi)
  have e : b' = a := e
  subst e
  rcases t with t | ⟨x, y, s2, ⟨z, e1, e2⟩, t⟩
  · exact .inl fun i hi => (t.1 i hi).trans ((s'.1 i hi).trans (s.1 i hi))
  have e1 : Phasing x z := e1
  have e2 : Counted z y := e2
  have k {i : UInt16} (hi : i ∈ ruhe) : x i = r i := (s2.1 i hi).trans ((s'.1 i hi).trans (s.1 i hi))
  refine .inr ⟨y, by rw [e2.2 _ (by decide), e1.phase, k (by decide), phaseTick_eq small], fun i hi => ?_, t⟩
  rw [e2.2 _ (by revert i; decide), e1.same _ (by revert i; decide) (by revert i; decide), k (by revert i; decide)]

theorem count_of {r r' : Ram} (h : ∀ a ∈ digitCells, r' a = r a) : count r' = count r := count_eq ⟨h _ (by decide), h _ (by decide), h _ (by decide)⟩

/-- A frame that is paused, or that moves `$77F`. -/
def Beat (r r' : Ram) : Prop := (∀ a ∈ ruhe, r' a = r a) ∨ r' 0x77F = phaseDown (r 0x77F)

/-- What a frame between the grab and `Door` leaves. -/
structure Stood (c c' : Plan.Core) : Prop where
  entry : Entry passing.Between c'
  free : c'.p.ram 0x747 = 0
  digits : ∀ a ∈ digitCells, c'.p.ram a = c.p.ram a
  beat : Beat c.p.ram c'.p.ram
  untouched : c'.p.ram 0x746 = 0 → Untouched c'.p.ram

variable {A : Area}

/-- **He slides**: `$746` stays 0. -/
theorem Area.slides (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (u : Untouched c.p.ram) (h7 : c.p.ram 0x747 = 0)
    (h4 : c.p.ram 0x0E = 4) (small : c.p.ram 0x77F ≤ 0x14) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Stood c c' ∧ c'.p.ram 0x746 = 0 ∧ c'.p.ram 0x0E ∈ ([2, 3, 4, 5, 6] : List UInt8) ∨ Entry passing.Off c') := by
  have hb : ¬ Busy c.p.ram := by unfold Busy; rw [h4]; decide
  have x := run_frame_of (js := slideJoints) slide_start slide_frame (Area.ending_entry hA he u.timer.toTimed)
    (.cons (by simp [VS.mem, h4]) ((lows_fit (Area.ending_entry hA he u.timer.toTimed).ram.mem).append (.cons (by simp [VS.mem, u.task]) (.cons (by simp [VS.mem, h7]) .nil))))
    (slide_needs h4)
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, ⟨e', tr⟩ | o⟩ := x.2 n c' t
  · have v := Area.untouched_next hA he u hb t e'.ram.mem.base.2.1
    refine ⟨n1, .inl ?_⟩
    rcases loop_read small tr with p | ⟨b, m, k, s⟩
    · exact ⟨⟨e', (p _ (by decide)).trans h7, fun a ha => p a (by revert a; decide), .inl p, fun _ => v⟩, v.task, by rw [p 0x0E (by decide), h4]; decide⟩
    · have s : slideWatch.Still b c'.p.ram := by
        rcases s with s | ⟨a, a', s, e, s'⟩
        · exact s
        · have e : a' = a := e
          subst e; exact s.trans s'
      refine ⟨⟨e', (s.1 _ (by decide)).trans ((k _ (by decide)).trans h7), fun a ha => (s.1 a (by revert a; decide)).trans (k a (by revert a; decide)),
        .inr ((s.1 _ (by decide)).trans m), fun _ => v⟩, v.task, ?_⟩
      rcases s.2 Unit.slides (by simp [slideWatch]) with e | e
      · rw [show c'.p.ram 0x0E = b 0x0E from e, k _ (by decide), h4]; decide
      · simpa [Unit.slides, VS.mem] using e
  · exact ⟨n1, .inr o⟩

/-- `$787` stays at `$18` or below. -/
theorem stand_clock {c : Plan.Core} (he : Entry passing.Between c) (h5 : c.p.ram 0x0E = 5) (h0 : c.p.ram 0x746 = 0) (hc : c.p.ram 0x787 ≤ 0x18)
    {n : Nat} {c' : Plan.Core} (t : Tick oneOne c n c') (e' : Entry passing.Between c') : c'.p.ram 0x787 ≤ 0x18 := by
  have x := run_frame_of (js := standJoints) stand_start stand_frame he
    (.cons (by simp [VS.mem, h5]) ((lows_fit he.ram.mem).append (.cons (by simp [VS.mem, h0]) .nil)))
    (Needs.trivial (fun j hj r => by
      simp only [standJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> trivial) _)
  obtain ⟨_, ⟨_, t⟩ | o⟩ := x.2 n c' t
  · refine Trail.stages (P := fun _ b => b 0x787 ≤ 0x18) (m := standWatch) rfl (fun i a b s p => by rw [s.1 0x787 (by decide)]; exact p) (fun _ _ p => p)
      (effsOf standJoints) 0 ⟨rfl, fun a b p e => ?_, rfl, fun a b p e => ?_, rfl, fun a b p e => ?_, trivial⟩ hc t
    · have e : b = a := e
      rw [e]; exact p
    · have e : Lowered a b := e
      exact e.small p
    · have e : b = a := e
      rw [e]; exact p
  · exact (o.ram.not_play e'.ram).elim

/-- **He walks**, until the frame in which `$746` leaves 0, and in that one too. -/
theorem Area.walks (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (u : Untouched c.p.ram) (h7 : c.p.ram 0x747 = 0)
    (h5 : c.p.ram 0x0E = 5) (small : c.p.ram 0x77F ≤ 0x14) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Stood c c' ∧ Busy c'.p.ram ∨ Entry passing.Off c') := by
  have e := Area.ending_entry hA he u.timer.toTimed
  have b : Busy c.p.ram := .inl h5
  have m := e.ram.mem
  have x := run_frame_of (js := arrivedJoints) arrived_start arrived_frame e
    (.cons (ends_mem.2 b) ((lows_fit m).append (.cons (by simp [VS.mem, u.task]) (.cons (by simp [VS.mem, h7]) .nil))))
    (Needs.trivial (fun j hj r => by
      simp only [arrivedJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> trivial) _)
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, ⟨e', tr⟩ | o⟩ := x.2 n c' t
  rotate_left
  · exact ⟨n1, .inr o⟩
  -- `$747`, `$0E` and the beat
  have h : c'.p.ram 0x747 = 0 ∧ Busy c'.p.ram ∧ Beat c.p.ram c'.p.ram := by
    rcases loop_read small tr with p | ⟨y, m, k, s⟩
    · exact ⟨(p _ (by decide)).trans h7, .inl ((p _ (by decide)).trans h5), .inl p⟩
    · refine ⟨(s.1 _ (by decide)).trans ((k _ (by decide)).trans h7), ?_, .inr ((s.1 _ (by decide)).trans m)⟩
      rcases s.2 ends (by simp [endWatch]) with e | e
      · exact .inl ((show c'.p.ram 0x0E = y 0x0E from e).trans ((k _ (by decide)).trans h5))
      · exact ends_mem.1 e
  have tm : Timer c'.p.ram := ⟨clock_mem (passing_mem.1 e'.ram.mem), stand_clock e h5 u.task u.timer.clock t e'⟩
  -- the digits and the slots
  have d : (∀ a ∈ digitCells, c'.p.ram a = c.p.ram a) ∧ (c'.p.ram 0x746 = 0 → Play.Stage 0 c'.p.ram) := by
    rcases u.slots with f | ⟨k, f⟩
    · have q : Fit (plain .digit [0, 1]) c.p.ram := by
        refine Fit.append (Fit.append (fun d hd => ?_) (.cons (by simp [VS.mem, u.task]) .nil)) (busy_fit b)
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hd
        exact f j
      have y := run_frame_of (js := idleJoints) ending_checked.idleS ending_checked.idle e (((lows_fit m).append q.left.left).append
        (.cons (ends_mem.2 b) (.cons (q.left.right _ (List.mem_singleton.2 rfl)) .nil)))
        (Needs.trivial (fun j hj r => by simp only [idleJoints, List.mem_cons, List.not_mem_nil, or_false] at hj; rcases hj with rfl | rfl <;> trivial) _)
      obtain ⟨_, ⟨_, t⟩ | o⟩ := y.2 n c' t
      · rcases idle_read q t with r | ⟨k, r⟩
        · exact ⟨r.2, fun _ => .idle r.1⟩
        · obtain ⟨g, tp⟩ := fit_top r.1
          exact ⟨r.2, fun _ => .digit k g tp⟩
      · exact (o.ram.not_play e'.ram).elim
    · have q : Fit (before k .digit [0, 1]) c.p.ram := by
        refine before_of (fun d hd => ?_) ?_ f.star f.on (by simp [u.task]) (busy_fit b)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
          exact f.others j (by simpa using (List.mem_filter.1 hj).2)
        · obtain ⟨a, b, c⟩ := f.castle
          exact .cons (by simp [VS.mem, a]) (.cons (by simp [VS.mem, b]) (.cons (by simpa [VS.mem] using c) .nil))
      have y := ending_checked.run (d := .digit) e q (.cons (ends_mem.2 b) (.cons (by simp [VS.mem, u.task]) (.cons (by simp [VS.mem, f.top]) .nil))) (fun e => by cases e)
      obtain ⟨_, ⟨_, t⟩ | o⟩ := y.2 n c' t
      · rcases digit_read (before_to q (by simp [u.task]) (busy_fit b)) t with r | r
        · refine ⟨fun a ha => r.2 a (List.mem_cons_of_mem _ ha), fun z => .digit k ?_ ((r.2 _ (by simp)).trans f.top)⟩
          have g : Fit (before k .digit [0, 1, 2]) c'.p.ram := r.1
          exact before_to g (by simp [z]) (tail_of_before g).2.2.2.2.2
        · exact ⟨r.2, fun _ => .after (behind_after (d := .digit) (by decide) (by decide) r.1)⟩
      · exact (o.ram.not_play e'.ram).elim
  exact ⟨n1, .inl ⟨⟨e', h.1, d.1, h.2.2, fun z => (d.2 z).untouched tm z⟩, h.2.1⟩⟩

/-- **Behind the grab, before `$746` leaves 0.** -/
theorem Area.stands (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (u : Untouched c.p.ram) (h7 : c.p.ram 0x747 = 0)
    (on : c.p.ram 0x0E = 4 ∨ c.p.ram 0x0E = 5) (small : c.p.ram 0x77F ≤ 0x14) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' →
      n = 1 ∧ (Stood c c' ∧ c'.p.ram 0x0E ∈ ([2, 3, 4, 5, 6] : List UInt8) ∨ Entry passing.Off c') := by
  rcases on with h | h
  · have x := Area.slides hA he u h7 h small
    exact ⟨x.1, fun n c' t => (x.2 n c' t).imp_right (·.imp_left fun s => ⟨s.1, s.2.2⟩)⟩
  · have x := Area.walks hA he u h7 h small
    refine ⟨x.1, fun n c' t => (x.2 n c' t).imp_right (·.imp_left fun s => ⟨s.1, ?_⟩)⟩
    rcases s.2 with e | e <;> rw [e] <;> decide

/-- The moves of `$77F` and the digits over such a frame, as `ToDoor` counts them. -/
theorem Stood.phased {c c' : Plan.Core} (s : Stood c c') {N E q : Nat} (p : Phased N E q c.p.ram) :
    count c'.p.ram = count c.p.ram ∧ (Phased (N + 1) E (q + 1) c'.p.ram ∨ (∀ a ∈ ruhe, c'.p.ram a = c.p.ram a) ∧ Phased N E (q + 1) c'.p.ram) := by
  refine ⟨count_of s.digits, ?_⟩
  obtain ⟨n, h1, h2, h3⟩ := p
  rcases s.beat with r | m
  · exact .inr ⟨r, n, h1, by omega, (r _ (by decide)).trans h3⟩
  · exact .inl ⟨n + 1, by omega, by omega, by rw [m, h3]; rfl⟩

#print axioms Area.stands
#print axioms Stood.phased
end Smb.Level.Surface.Unit
