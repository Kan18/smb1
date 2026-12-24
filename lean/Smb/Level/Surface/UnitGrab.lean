import Smb.Level.Surface.UnitGripFrame

/-!
# The frame of the grab leaves the game timer alone, and it moves `$77F`

`Area.grip_digits`: a frame that starts with `$746` = 0 and `$0E` not 5 leaves the three digits alone, or `$0E` is 8, 9, `$A` or `$C` behind it.
`Area.grab`: so the digits stay in the frame that takes `$0E` to 4 or 5; and it is not paused, since a paused frame keeps `$0E`.
`Area.gripped` is the step `Gripped.of_start` for such a frame.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

/-- A cut `e` among cuts that keep `I`: it is passed, or `I` stays. -/
theorem trail_through {I : List UInt16} {e : (Ram → Ram → Prop) × Follow} {es2 : List ((Ram → Ram → Prop) × Follow)} :
    ∀ (es1 : List ((Ram → Ram → Prop) × Follow)) {m : Follow} {r r' : Ram}, m.solo = false → (∀ i ∈ I, i ∈ m.held) →
    (∀ x ∈ es1 ++ es2, (∀ a b, x.1 a b → ∀ i ∈ I, b i = a i) ∧ x.2.solo = false ∧ ∀ i ∈ I, i ∈ x.2.held) →
    Trail m (es1 ++ e :: es2) r r' → (∀ i ∈ I, r' i = r i) ∨ ∃ a b, e.1 a b ∧ Trail e.2 es2 b r'
  | [], m, r, r', hs, hm, h, t => by
    rcases t with t | ⟨a, b, _, k, t⟩
    · rw [hs] at t
      exact .inl (Trail.keeps es2 hs hm h t)
    · exact .inr ⟨a, b, k, t⟩
  | x :: es1, m, r, r', hs, hm, h, t => by
    have h' : ∀ y ∈ es1 ++ es2, _ := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases t with t | ⟨a, b, s, k, t⟩
    · rw [hs] at t
      exact trail_through es1 hs hm h' t
    · obtain ⟨e1, e2, e3⟩ := h x List.mem_cons_self
      exact (trail_through es1 e2 e3 h' t).imp_left fun j i hi => (j i hi).trans ((e1 a b k i hi).trans (s.1 i (hm i hi)))

theorem grip_trail {r r' : Ram} (t : Trail running (effsOf gripJoints) r r') : (∀ a ∈ digitCells, r' a = r a) ∨ r' 0x0E ∈ counting := by
  have same {a b : Ram} (h : b = a) : ∀ i ∈ digitCells, b i = a i := fun _ _ => h ▸ rfl
  have keep : ∀ x ∈ effsOf (gripJoints.take 6) ++ effsOf (gripJoints.drop 7), (∀ a b, x.1 a b → ∀ i ∈ digitCells, b i = a i) ∧ x.2.solo = false ∧
      ∀ i ∈ digitCells, i ∈ x.2.held := by
    intro x hx
    simp only [effsOf, gripJoints, List.take, List.drop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun a b e i hi => ?_, rfl, by decide⟩
      have e : Lowered a b := e
      exact e.same i (by revert i; decide) (by revert i; decide)
    · exact ⟨fun _ _ e => same e, rfl, by decide⟩
    · exact ⟨fun _ _ e => same e, rfl, by decide⟩
    · exact ⟨fun _ _ e => same e, rfl, by decide⟩
    · exact ⟨fun _ _ e => same e, rfl, by decide⟩
    · refine ⟨fun a b e i hi => ?_, rfl, by decide⟩
      have e : TimeUp a b := e
      exact e.2 i (by revert i; decide) (by revert i; decide)
    · exact ⟨fun _ _ e => same e, rfl, by decide⟩
  rcases trail_through (I := digitCells) (effsOf (gripJoints.take 6)) (e := (((runJoint.rooted 0xF7).knowing (0x0E, .set counting)).eff, gripWatch))
      (es2 := effsOf (gripJoints.drop 7)) rfl (by decide) keep t with k | ⟨a, b, ⟨h8, m, e, k⟩, t⟩
  · exact .inl k
  · have g := Trail.keeps (I := [0x0E]) (effsOf (gripJoints.drop 7)) (m := gripWatch) rfl (by decide) (fun x hx => by
      simp only [effsOf, gripJoints, List.drop, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact ⟨fun _ _ e => fun _ _ => by have e := e; exact congrFun e _, rfl, by decide⟩) t 0x0E (by decide)
    refine .inr ?_
    rw [g, k.same _ (by decide) (by decide), e.2.2 _ (by decide) (by decide)]
    simpa [VS.mem] using h8

variable {A : Area}

/-- **`RunGameTimer` takes a unit only if `$0E` is 8 or more behind the frame.** -/
theorem Area.grip_digits (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (h0 : c.p.ram 0x746 = 0)
    (h5 : c.p.ram 0x0E ≠ 5) {n : Nat} {c' : Plan.Core} (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) :
    (∀ a ∈ digitCells, c'.p.ram a = c.p.ram a) ∨ c'.p.ram 0x0E ∈ counting := by
  have e := Area.ending_entry hA he t
  have x := run_frame_of (js := gripJoints) run_start grip_frame e
    (.cons (by simp [VS.mem, h0]) (.cons (run_task ((passing_mem.1 e.ram.mem).glob 0x0E) h5) .nil))
    (Needs.trivial (fun j hj r => by
      simp only [gripJoints, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) _)
  obtain ⟨_, ⟨_, t⟩ | o⟩ := x.2 n c' tick
  · exact grip_trail t
  · exact (o.ram.task_ne play).elim

/-- **A frame that changes `$0E` moves `$77F`** (with `$747` = 0 at its start). -/
theorem Area.changed_moves (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (hb : ¬ Busy c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14) (h100 : 100 ≤ count c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) (new : c'.p.ram 0x0E ≠ c.p.ram 0x0E) : c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) := by
  have e := Area.ending_entry hA he t
  have x := run_frame_of (js := goingJoints) going_start going_frame e
    (.cons (walks_mem e.ram.mem hb) (.cons (by simp [VS.mem, h0]) (.cons (by simp [VS.mem, h7]) (.cons (hundred_mem t.digits h100) .nil))))
    (Needs.trivial (fun j hj r => by
      simp only [goingJoints, hitRest, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial) _)
  obtain ⟨_, ⟨_, t⟩ | o⟩ := x.2 n c' tick
  · exact (rest_or_moved small t).resolve_left fun p => new (p 0x0E (by decide))
  · exact (o.ram.task_ne play).elim

/-- **The frame of the grab**: `$0E` is 4 or 5 behind it and was neither before. It moves `$77F` and leaves the digits alone. -/
theorem Area.grab (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram) (hb : ¬ Busy c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0) (small : c.p.ram 0x77F ≤ 0x14) (h100 : 100 ≤ count c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) (h4 : c.p.ram 0x0E ≠ 4) (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    c'.p.ram 0x77F = phaseDown (c.p.ram 0x77F) ∧ (∀ a ∈ digitCells, c'.p.ram a = c.p.ram a) ∧ count c'.p.ram = count c.p.ram := by
  have h5 : c.p.ram 0x0E ≠ 5 := fun e => hb (.inl e)
  have d := (Area.grip_digits hA he t h0 h5 tick play).resolve_right fun h => by
    rcases on with e | e <;> rw [e] at h <;> exact absurd h (by decide)
  refine ⟨Area.changed_moves hA he t hb h0 h7 small h100 tick play fun e => ?_, d, count_eq ⟨d _ (by decide), d _ (by decide), d _ (by decide)⟩⟩
  rcases on with g | g
  · exact h4 (e.symm.trans g)
  · exact h5 (e.symm.trans g)

/-- **`Gripped` behind the frame of the grab.** -/
theorem Area.gripped (hA : A.fitsClock = true) {N E M q : Nat} {c : Plan.Core} (h : Tied (N + 8) E M q c.p.ram) (he : Entry A.Between c) (t : Timer c.p.ram)
    (hb : ¬ Busy c.p.ram) (h0 : c.p.ram 0x746 = 0) (h7 : c.p.ram 0x747 = 0) (h100 : 100 ≤ count c.p.ram) {n : Nat} {c' : Plan.Core}
    (tick : Tick oneOne c n c') (play : c'.p.ram 0x772 = 3) (h4 : c.p.ram 0x0E ≠ 4) (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) :
    Gripped N E M (q + 1) c'.p.ram :=
  have g := Area.grab hA he t.toTimed hb h0 h7 h.phased.small h100 tick play h4 on
  Gripped.of_start h t.clock g.1 g.2.2

#print axioms Area.gripped
end Smb.Level.Surface.Unit
