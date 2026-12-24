import Smb.Bound.SweepAgain
import Smb.Level.Title.First
import Smb.Level.Pipe.GameOver

/-!
# Every later start of 1-1, with the state the level starts from

The legs of `Pipe.Reload` and `Pipe.GameOver` once more, with `Start` at their ends: besides `Restart` it gives `startLayout`. The
leg after a game over holds for every deadline here, since the title is one of the closed sets of `before_first`.
-/
namespace Smb.Level.Title
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Bound.Sweep Smb.Bound.Sweep.Titles Smb.Bound.Sweep.Again

/-- Normal control at the start of 1-1: `Restart`, with the game timer at 400, no enemies, and the pointer to the bonus room. -/
structure Start (c : Plan.Core) : Prop where
  restart : Restart c
  layout : Has c.p.ram startLayout

theorem _root_.Smb.Bound.Sweep.Fresh.layout {c : Plan.Core} (h : Fresh c) : Has c.p.ram startLayout :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem _root_.Smb.Bound.Sweep.FreshStart.start {c : Plan.Core} (h : FreshStart c) : Start c := ⟨h.restart, h.fresh.layout⟩

theorem tick_le {c d : Plan.Core} {n : Nat} (t : Tick pipeSpec c n d) : n ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, h | h⟩ := t <;> omega

theorem paysStart_sound {m : Mark} (h : paysStart Smb.Bound.Sweep.Reload.rows m = true) {c : Plan.Core} (code : Code cart c.p) (al : Aligned c)
    (fit : Fits (entry m.node.g) c.p) : On Smb.Bound.Sweep.Reload.rows 0 c ∨ Start c := by
  simp only [paysStart, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨hand, time⟩, new⟩ | h
  · exact .inr ⟨⟨code, al, ⟨_, fit, hand⟩, fit.byte time⟩, fit.exactly new⟩
  · obtain ⟨x, hx, f⟩ := parts_fit fit
    obtain ⟨r, hr, z⟩ := List.any_eq_true.1 (List.all_eq_true.1 h x hx)
    simp only [inside, Bool.and_eq_true] at z
    exact .inl ⟨code, al, r, hr, Nat.zero_le _, f.mono z.2⟩

/-- **A handler run of the load.** Its rank is paid, and control comes with `startLayout`. -/
theorem load_again {b : Nat} {c : Plan.Core} (h : On Smb.Bound.Sweep.Reload.rows b c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → On Smb.Bound.Sweep.Reload.rows (b - n) d ∨ (b ≤ n ∧ Start d) := by
  obtain ⟨code, al, r, hr, le, fit⟩ := h
  obtain ⟨safe, step⟩ := row_run (List.all_eq_true.1 Reload.valid r hr) code al fit
  refine ⟨safe, fun n d t => ?_⟩
  rcases step n d t with ⟨x, y⟩ | ⟨x, y, r', hr', le', z⟩
  · have mem : r ∈ close := List.mem_filter.2 ⟨hr, decide_eq_true (Nat.le_trans x (tick_le t))⟩
    obtain ⟨m, ok, code', al', f⟩ := (load_with (List.all_eq_true.1 close_ok r mem) code al fit).2 n d t
    rcases paysStart_sound ok code' al' f with o | s
    · obtain ⟨x', y', r', hr', _, z⟩ := o
      exact .inl ⟨x', y', r', hr', by omega, z⟩
    · exact .inr ⟨by omega, s⟩
  · exact .inl ⟨x, y, r', hr', by omega, z⟩

theorem load_leg (T b : Nat) : Leg pipeSpec T (fun q c => On Smb.Bound.Sweep.Reload.rows (b - q) c) fun q c => b ≤ q ∧ Start c :=
  Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (load_again h).1) fun q c n d _ h t _ =>
    ((load_again h).2 n d t).imp (fun o => by rwa [Nat.sub_sub] at o) fun s => ⟨by omega, s.2⟩

/-- `Pipe.reload` with `Start`. -/
theorem reload (T start : Nat) : Leg pipeSpec T (fun q c => start ≤ q ∧ Reloading c) fun q c => start + 154 ≤ q ∧ Start c := by
  refine Leg.comp (B := fun q c => On Smb.Bound.Sweep.Reload.rows (start + 154 - q) c) ?_ (load_leg T (start + 154))
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (first_load h.2).1) fun q c n d _ h t _ => .inr ?_
  have le := tick_le t
  rcases (first_load h.2).2 n d t with ⟨a, _⟩ | ⟨a, b, r, hr, le, f⟩
  · omega
  · exact .inl ⟨a, b, r, hr, by omega, f⟩

/-- `Pipe.dying` with `Start`. -/
theorem dying (T start : Nat) : Leg pipeSpec T (fun q c => start ≤ q ∧ Dying c)
    fun q c => (start + 155 ≤ q ∧ Start c) ∨ (start + 1 ≤ q ∧ Ending c) := by
  refine Leg.comp (B := fun q c => start + 1 ≤ q ∧ Reloading c) ?_
    ((reload T (start + 1)).mono (fun _ _ h => h) fun q c _ h => .inl ⟨by omega, h.2⟩)
  refine Leg.of_inv _ (fun _ _ h => h) (fun _ _ _ h => (death h.2).1) fun q c n d _ h t _ => ?_
  obtain ⟨one, r | r | r⟩ := (death h.2).2 n d t
  · exact .inr (.inl ⟨by omega, r⟩)
  · exact .inr (.inr (.inr ⟨by omega, r⟩))
  · exact .inl ⟨by omega, r⟩

/-! ## After a game over -/

/-- After the first run of the game over: its screens, or the load for the other player, or the title and what follows it. -/
inductive After (c : Plan.Core) : Prop
  | over (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Over.overs, Fits r c.p)
  | new (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Over.news, Fits r c.p)
  | load (on : On Smb.Bound.Sweep.Reload.rows 0 c)
  | title (h : Before c)

theorem after_run {c : Plan.Core} (h : After c) : Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → After d ∨ Start d := by
  cases h with
  | over code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · have ok := List.all_eq_true.1 Over.screens_all r hr
        simp only [overOk, Bool.and_eq_true] at ok
        obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, _, code', al', f⟩ := step n d t
        exact .inl (.over code' al' (among_sound h f))
      · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 zeros_ok r hr) code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, _, code', al', f⟩ := step n d t
        exact .inl (.title (.title (begins_sound h code' al' f)))
    · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 turns_ok r hr) code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, _, code', al', f⟩ := step n d t
      exact (paysStart_sound h code' al' f).imp .load id
  | load on =>
    obtain ⟨safe, step⟩ := load_again on
    exact ⟨safe, fun n d t => (step n d t).imp (fun o => .load (by rwa [Nat.zero_sub] at o)) (·.2)⟩
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Again.news_ok r hr) code fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, h, _, code', al', f⟩ := step n d t
    exact (paysStart_sound h code' al' f).imp .load id
  | title h =>
    obtain ⟨safe, step⟩ := before_run checked h
    exact ⟨safe, fun n d t => (step n d t).imp .title (·.start)⟩

/-- The first run of the game over leads to its screens. -/
theorem first_after {c d : Plan.Core} {n : Nat} (h : Ending c) (half : c.p.ram 0x75B = 0) (t : Tick pipeSpec c n d) : After d := by
  cases (first_over h half).2 n d t 0 with
  | over code al fit => exact .over code al fit
  | title code al fit time =>
    obtain ⟨r, hr, fit⟩ := fit
    have m := VS.sub_sound (List.all_eq_true.1 timers_ok r hr) (fit.glob 0x7A2)
    simp only [below, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at m
    obtain ⟨i, lt, e⟩ := m
    have v : (d.p.ram 0x7A2).toNat ≤ 24 := by rw [← e, Nat.toUInt8, UInt8.toNat_ofNat']; omega
    have : slack (d.p.ram 0x77F) ≤ 20 := by
      unfold slack; split
      · rename_i h; have := UInt8.lt_iff_toNat_lt.1 h; simp at this; omega
      · split <;> omega
    unfold clock at time
    omega
  | new code al fit => exact .new code al fit
  | load on => exact .load on

/-- **After the last life, for any deadline**, when the halfway page is 0: every handler run is safe until the next normal
control, and that is the start of 1-1. -/
theorem ending (T start : Nat) :
    Leg pipeSpec T (fun q c => start ≤ q ∧ Ending c ∧ c.p.ram 0x75B = 0) fun q c => start ≤ q ∧ Start c := by
  refine Leg.of_inv (fun q c => start ≤ q ∧ ((Ending c ∧ c.p.ram 0x75B = 0) ∨ After c)) (fun _ _ h => ⟨h.1, .inl h.2⟩)
    (fun q c _ h => ?_) fun q c n d _ h t _ => ?_
  · rcases h.2 with e | l
    · exact (first_over e.1 e.2).1
    · exact (after_run l).1
  · rcases h.2 with e | l
    · refine .inl ⟨by omega, .inr ?_⟩
      exact first_after e.1 e.2 t
    · rcases (after_run l).2 n d t with x | x
      · exact .inl ⟨by omega, .inr x⟩
      · exact .inr ⟨by omega, x⟩

#print axioms reload
#print axioms dying
#print axioms ending
end Smb.Level.Title
