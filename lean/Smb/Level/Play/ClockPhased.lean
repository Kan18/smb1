import Smb.Level.Play.ClockTicksLoop
import Smb.Level.Play.ClockTicksAny
import Smb.Level.Play.Clock
import Smb.Level.Phase

/-!
# A frame of play moves `$77F`, unless it is paused or frozen

`Area.clock_phase`: what `PhaseStep` says holds for every frame of an area that fits `clock`, under the conditions of
`Area.clock_runs` (`$746 = 0` and `$0E ≠ 5` at its start). Nothing is said of the frames with `$0E = 5` or `$746 ≠ 0`, the walk to the castle and the end.
-/
namespace Smb.Level.Play
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

theorem phaseTick_eq {u : UInt8} (h : u ≤ 0x14) : phaseTick u = phaseDown u := by
  unfold phaseTick phaseDown
  by_cases z : u = 0
  · subst z; decide
  · rw [if_neg z, if_pos]
    bv_decide

/-- Cells that every mode follows and no cut changes stay. -/
theorem Trail.keeps {I : List UInt16} : ∀ (es : List ((Ram → Ram → Prop) × Follow)) {m : Follow} {r r' : Ram}, m.solo = false → (∀ i ∈ I, i ∈ m.held) →
    (∀ e ∈ es, (∀ a b, e.1 a b → ∀ i ∈ I, b i = a i) ∧ e.2.solo = false ∧ ∀ i ∈ I, i ∈ e.2.held) → Trail m es r r' → ∀ i ∈ I, r' i = r i
  | [], _, _, _, _, hm, _, t => fun i hi => t.1 i (hm i hi)
  | e :: es, m, r, r', hs, hm, h, t => by
    have h' : ∀ e ∈ es, _ := fun e he => h e (List.mem_cons_of_mem _ he)
    rcases t with t | ⟨a, b, s, k, t⟩
    · rw [hs] at t
      exact Trail.keeps es hs hm h' t
    · obtain ⟨e1, e2, e3⟩ := h e List.mem_cons_self
      exact fun i hi => (Trail.keeps es e2 e3 h' t i hi).trans ((e1 a b k i hi).trans (s.1 i (hm i hi)))

/-- Behind the loop nothing changes `$77F` and `$09`. -/
theorem rest_trail {m : Follow} (hs : m.solo = false) (hm : ∀ i ∈ phaseWatch.held, i ∈ m.held) {r r' : Ram} (t : Trail m (effsOf restJoints) r r') :
    r' 0x77F = r 0x77F ∧ r' 0x09 = r 0x09 := by
  have same {a b : Ram} (h : b = a) : ∀ i ∈ phaseWatch.held, b i = a i := fun _ _ => h ▸ rfl
  have k := Trail.keeps (I := phaseWatch.held) (effsOf restJoints) hs hm (fun e he => ?_) t
  · exact ⟨k _ (by decide), k _ (by decide)⟩
  simp only [effsOf, restJoints, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ e => same e, rfl, fun _ h => h⟩
  · exact ⟨fun _ _ e => same e, rfl, fun _ h => h⟩
  · exact ⟨fun _ _ e => same e, rfl, fun _ h => h⟩
  · refine ⟨fun a b e i hi => ?_, rfl, fun _ h => h⟩
    have e : TimeUp a b := e
    exact e.2 i (by revert i; decide) (by revert i; decide)
  · refine ⟨?_, rfl, fun _ h => h⟩
    rintro a b ⟨m, e, k⟩ i hi
    exact (k.same _ (by revert i; decide) (by revert i; decide)).trans (e.2.2 _ (by revert i; decide) (by revert i; decide))
  · exact ⟨fun _ _ e => same e, rfl, fun _ h => h⟩

theorem loop_trail {r r' : Ram} (small : r 0x77F ≤ 0x14) (t : Trail phaseWatch (effsOf loopJoints) r r') : PhaseStep r r' := by
  rcases t with t | ⟨a, c, s, ⟨x, e1, e2⟩, t⟩
  · obtain ⟨g1, g2⟩ := rest_trail (m := phaseWatch) rfl (fun _ h => h) t
    exact .paused g1 g2
  · have e1 : Phasing a x := e1
    have e2 : Counted x c := e2
    refine .moved ?_
    rw [(rest_trail (m := phaseWatch) rfl (fun _ h => h) t).1, e2.2 _ (by decide), e1.phase, s.1 _ (by decide), phaseTick_eq small]

theorem any_trail {r r' : Ram} (small : r 0x77F ≤ 0x14) (two : 2 ≤ r 0x747) (t : Trail phaseWatch (effsOf anyJoints) r r') : PhaseStep r r' := by
  have behind {a : Ram} (h1 : a 0x77F = r 0x77F ∨ a 0x77F = phaseDown (r 0x77F)) (h2 : a 0x09 = r 0x09)
      (t : Trail phaseWatch (effsOf (anyJoints.drop 1)) a r') : PhaseStep r r' := by
    rcases t with t | ⟨x, y, s, e, t⟩
    · obtain ⟨g1, g2⟩ := rest_trail (m := phaseWatch) rfl (fun _ h => h) t
      rcases h1 with h1 | h1
      · exact .paused (g1.trans h1) (g2.trans h2)
      · exact .moved (g1.trans h1)
    · have e : Counted x y := e
      obtain ⟨g1, g2⟩ := rest_trail (m := phaseWatch) rfl (fun _ h => h) t
      have k : r' 0x77F = a 0x77F := by rw [g1, e.2 _ (by decide), s.1 _ (by decide)]
      rcases h1 with h1 | h1
      · exact .frozen (k.trans h1) (by rw [g2, e.1, s.1 _ (by decide), h2]) two
      · exact .moved (k.trans h1)
  rcases t with t | ⟨x, y, s, e, t⟩
  · exact behind (.inl rfl) rfl t
  · have e : Phasing x y := e
    exact behind (.inr (by rw [e.phase, s.1 _ (by decide), phaseTick_eq small])) ((e.same _ (by decide) (by decide)).trans (s.1 _ (by decide))) t

/-- **What a frame of play does to `$77F`.** -/
theorem Area.clock_phase {A : Area} (hA : A.fitsClock = true) {c : Plan.Core} (he : Entry A.Between c) (t : Timed c.p.ram)
    (h0 : c.p.ram 0x746 = 0) (h5 : c.p.ram 0x0E ≠ 5) (small : c.p.ram 0x77F ≤ 0x14) {n : Nat} {c' : Plan.Core} (tick : Tick main.spec c n c')
    (play : c'.p.ram 0x772 = 3) : n = 1 ∧ PhaseStep c.p.ram c'.p.ram := by
  have e := Area.clock_entry hA he t
  have e : Entry passing.Between c := { e with ram := ⟨passing_mem.2 e.ram.mem, e.ram.two, e.ram.decimal⟩ }
  have run {d : UInt16 × VS} (hd : d ∈ runStart) : d.2.mem (c.p.ram d.1) = true := by
    simp only [runStart, tasks, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h0]
    · exact run_task (e.ram.mem.glob 0x0E) h5
  by_cases two : 2 ≤ c.p.ram 0x747
  · have r := (Area.handler (js := anyJoints) any_start any_frame (Area.routine passing_loader) e (fun _ => run) (Area.no_exit rfl c)
      (any_needs _)).2 n c' (tick_of passing_spec tick)
    refine ⟨r.1, ?_⟩
    rcases r.2.ram with ⟨_, tr⟩ | o
    · exact any_trail small two tr
    · exact (o.task_ne play).elim
  · have r := (Area.handler (js := loopJoints) loop_start loop_frame (Area.routine passing_loader) e (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
        revert two; generalize c.p.ram 0x747 = u; intro two; bv_decide
      · exact run hd) (Area.no_exit rfl c) (loop_needs _)).2 n c' (tick_of passing_spec tick)
    refine ⟨r.1, ?_⟩
    rcases r.2.ram with ⟨_, tr⟩ | o
    · exact loop_trail small tr
    · exact (o.task_ne play).elim

#print axioms Area.clock_phase
end Smb.Level.Play
