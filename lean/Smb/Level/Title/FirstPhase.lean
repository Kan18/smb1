import Smb.Bound.SweepFirstTimer
import Smb.Level.Title.First
import Smb.Level.Phase

/-!
# The phase of `$77F` at the first control

`before_start_one`: the leg `before_start` with `$77F` = 1 at its end, on every path. The load of the level waits for the timer that
runs once in 21 moves of `$77F`, so nothing before it matters. `phased_start` is what that says as a phase: 146 moves and 17 other
charges, together 163. Counted from boot the fastest path has 162 moves and one other charge (the area clear), but `$77F` is not 0
there: it is 16, which is 5 moves after 0. 162 + 5 - 21 = 146.
-/
namespace Smb.Level.Title
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Bound.Sweep Smb.Bound.Sweep.Titles

section
attribute [local irreducible] First.rows Smb.Bound.Sweep.Reload.rows Smb.Bound.Sweep.Reload.masks Smb.Bound.Sweep.Reload.ranks

/-- Each mask of the load of a new game is one of `Reload.rows` with `firstTurn`. -/
theorem ranked {r : Node} (h : r ∈ First.rows) : ∃ x ∈ Smb.Bound.Sweep.Reload.rows, r = First.turned x.2 := by
  unfold First.rows at h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  have e : Smb.Bound.Sweep.Reload.rows.map Prod.snd = Smb.Bound.Sweep.Reload.masks := by
    unfold Smb.Bound.Sweep.Reload.rows; exact List.map_snd_zip First.ranked_ok
  rw [← e] at hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  exact ⟨x, hx, rfl⟩

theorem still_loading {n : Node} (h : ((parts n).all fun x => First.rows.any (inside x)) = true) {c : Plan.Core} (code : Code cart c.p)
    (al : Aligned c) (fit : Fits n c.p) : Loading c := by
  obtain ⟨x, hx, f⟩ := parts_fit fit
  exact ⟨code, al, among_sound (l := First.rows) (List.all_eq_true.1 h x hx) f⟩

/-- **A run of the load that ends at control leaves `$77F` = 1.** -/
theorem load_one {c d : Plan.Core} {n : Nat} (h : Loading c) (t : Tick pipeSpec c n d) : Loading d ∨ d.p.ram 0x77F = 1 := by
  obtain ⟨code, al, r, hr, fit⟩ := h
  obtain ⟨x, hx, rfl⟩ := ranked hr
  have low (le : x.1 ≤ 2) : Loading d ∨ d.p.ram 0x77F = 1 := by
    have mem : First.turned x.2 ∈ First.close := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true le⟩, rfl⟩
    obtain ⟨m, ok, code', al', f⟩ := (load_with (List.all_eq_true.1 First.close_ok _ mem) code al fit).2 n d t
    rcases Bool.or_eq_true_iff.1 ok with ok | ok
    · exact .inr (f.byte ok)
    · exact .inl (still_loading ok code' al' f)
  have cost : n ≤ 2 := by obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := t <;> omega
  have fit' : Fits x.2 c.p := fit.mono (List.all_eq_true.1 First.turned_ok x hx)
  rcases (row_run (List.all_eq_true.1 Smb.Bound.Sweep.Reload.valid x hx) code al fit').2 n d t with ⟨le, _⟩ | ⟨_, _, y, hy, _, f⟩
  · exact low (Nat.le_trans le cost)
  · rcases (load_run load_all ⟨code, al, _, hr, fit⟩).2 n d t with l | s
    · exact .inl l
    · exact absurd s.landing.controls.2.2 (f.ne (List.all_eq_true.1 First.waits_ok y hy))
end

/-- `before_run` for `$77F`: control comes only out of the load. -/
theorem before_one {c d : Plan.Core} {n : Nat} (h : Before c) (t : Tick pipeSpec c n d) : Before d ∨ d.p.ram 0x77F = 1 := by
  cases h with
  | title h =>
    obtain ⟨code, al, x, hx, fit, time⟩ := h
    have tag := List.all_eq_true.1 tags_ok x hx
    simp only [tagOk, Bool.and_eq_true, decide_eq_true_eq] at tag
    refine .inl ?_
    by_cases far : 22 ≤ clock c.p.ram
    · obtain ⟨code', al', ⟨y, hy, f, le⟩ | ⟨y, hy, f⟩⟩ := (clock_run (List.all_eq_true.1 checked.titles x hx) code al fit far).2 n d t
      · obtain ⟨z, hz, rfl, next⟩ := mem_after hy
        refine .title ⟨code', al', z, hz, f, fun nz => ?_⟩
        obtain ⟨a, b⟩ := next nz
        have := time a
        omega
      · exact .new code' al' ⟨y, hy, f⟩
    · have zero : x.1 = 0 := Classical.byContradiction fun nz => by
        have := time nz; omega
      have mem : x ∈ rows.filter fun x => x.1 == 0 := List.mem_filter.2 ⟨hx, by simp [zero]⟩
      rcases (wait_run (fun k hk => List.all_eq_true.1 (checked.demo k hk) x mem) checked.tapes code fit (fit.ne tag.2) (by omega)).2 n d t
        with e | e
      · exact .demo e
      · exact .home e
  | demo h => exact .inl (((tape_run h).2 n d t).elim .demo .home)
  | home h =>
    obtain ⟨m, ok, code', al', f⟩ := (home_run home h).2 n d t
    exact .inl (.title (begins_sound ok code' al' f))
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨m, h, _, code', al', f⟩ := (sweep_run (List.all_eq_true.1 First.news_wait r hr) code fit).2 n d t
    exact .inl (.load (still_loading h code' al' f))
  | load h => exact (load_one h t).imp .load id

/-- **From power-on to the first control, for any deadline, with `$77F`.** -/
theorem before_start_one (T : Nat) (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    (ok : ∀ r, S.ok r = true → pipeSpec.ok r = true) :
    Leg S T (Seed initialLayer) (Arrived 163 fun c => FreshStart c ∧ c.p.ram 0x77F = 1) := by
  refine leg_weaken out ok ?_
  have leg : Leg pipeSpec T (Seed initialLayer) (fun _ c => FreshStart c ∧ c.p.ram 0x77F = 1) :=
    Leg.of_inv (fun _ c => Before c) (fun _ _ h => seeded h) (fun _ _ _ h => (before_run checked h).1)
      fun _ _ n d _ h t _ => (before_one h t).elim .inl fun one => ((before_run checked h).2 n d t).imp id fun s => ⟨s, one⟩
  intro q₀ c₀ h q c path lt ne
  have lift : ∀ {q c}, Until pipeSpec (Arrived 163 fun c => FreshStart c ∧ c.p.ram 0x77F = 1) q₀ c₀ q c →
      Until pipeSpec (fun _ c => FreshStart c ∧ c.p.ram 0x77F = 1) q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne ⟨no_control h p e.1.landing.controls, e⟩) t
  exact leg q₀ c₀ h q c (lift path) lt (ne.imp id fun ne e => ne ⟨no_control h path e.1.landing.controls, e⟩)

/-- `$77F` = 1 at charge 163 or later is the phase after 146 moves, with 17 other charges. -/
theorem phased_one {q : Nat} {r : Ram} (late : 163 ≤ q) (one : r 0x77F = 1) : Phased 146 17 q r :=
  ⟨146, Nat.le_refl _, by omega, one.trans (by rw [phase_eq]; rfl)⟩

/-- **`before_start_level` with the phase.** -/
theorem before_start_phased (T : Nat) :
    Leg oneOne T (Seed initialLayer) fun q c => Arrived 163 FreshStart q c ∧ c.p.ram 0x77F = 1 ∧ Phased 146 17 q c.p.ram :=
  (before_start_one T oneOne (fun _ h => (Bool.or_eq_false_iff.1 h).1) fun _ h => h).mono (fun _ _ h => h)
    fun _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2, phased_one h.1 h.2.2⟩

#print axioms before_start_one
#print axioms before_start_phased
end Smb.Level.Title
