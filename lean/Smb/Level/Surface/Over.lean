import Smb.Bound.SweepEnded00
import Smb.Bound.SweepEnded01
import Smb.Bound.SweepEnded50
import Smb.Bound.SweepEnded51
import Smb.Bound.SweepEndedRuns
import Smb.Level.Surface.Fell
import Smb.Level.Title.Again

/-!
# After the end of a game on 1-1's surface

`Finished v p` is mode 3, task 0, with the other player's halfway page `v` in `$762`. `over_from`: control comes back after at least 155
charges. If the other player has a life left, this is the load from page `v` (`$75B` and `$762` change places). Otherwise, or with
one player, the title clears both cells, and a new game starts at page 0.
-/
namespace Smb.Level.Surface
open Smb.Bound.Sweep Smb.Plan Smb.Hardware Smb.Abs Smb.Mach Smb.Sim Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Pipe

/-- Between the end of a game and the next load of 1-1: the screens of the game over, or the title and what follows it. -/
inductive Ended (v : UInt8) (c : Plan.Core) : Prop
  | over (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Ended.overs v, Fits r c.p)
  | title (h : Titles.Title c)
  | demo (h : InTape c)
  | home (h : Home c)
  | new (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Titles.news, Fits r c.p)

/-- The load of the level, `b` charges or more before control: from page 0, or from the other player's halfway page. -/
def Loads (v : UInt8) (b : Nat) (c : Plan.Core) : Prop := On Smb.Bound.Sweep.Reload.rows b c ∨ (v = 5 ∧ On HalfLoad.rows b c)

private theorem screens_all {v : UInt8} (hv : v = 0 ∨ v = 5) : (Ended.screens v).all (overOk (Ended.overs v)) = true := by
  rcases hv with rfl | rfl
  · exact Over.join Ended.screens00 Ended.screens01
  · exact Over.join Ended.screens50 Ended.screens51

theorem pays_load {v : UInt8} {c d : Plan.Core} {n : Nat} {m : Mark} (h : pays Smb.Bound.Sweep.Reload.rows 154 m = true)
    (t : Tick pipeSpec c n d) (code : Code cart d.p) (al : Aligned d) (fit : Fits (entry m.node.g) d.p) (cost : m.seen = true → n = 2) :
    Loads v (154 - n) d := by
  have := Title.tick_le t
  rcases pays_sound h code al fit cost t.pos with ⟨x, _⟩ | x
  · omega
  · exact .inl x

/-- **One handler run between two games.** -/
theorem ended_run {v : UInt8} (hv : v = 0 ∨ v = 5) {c : Plan.Core} (h : Ended v c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Ended v d ∨ Loads v (154 - n) d := by
  have K := Title.checked
  cases h with
  | over code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · have ok := List.all_eq_true.1 (screens_all hv) r hr
        simp only [overOk, Bool.and_eq_true] at ok
        obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, _, code', al', f⟩ := step n d t
        exact .inl (.over code' al' (among_sound h f))
      · have ok := List.all_eq_true.1 (List.all_eq_true.1 Ended.zeros_ok v (by simpa using hv)) r hr
        obtain ⟨safe, step⟩ := sweep_run ok code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, _, code', al', f⟩ := step n d t
        exact .inl (.title (Titles.begins_sound h code' al' f))
    · rcases hv with rfl | rfl
      · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Ended.turns0 r hr) code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, cost, code', al', f⟩ := step n d t
        exact .inr (pays_load h t code' al' f cost)
      · obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Ended.turns5 r hr) code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, cost, code', al', f⟩ := step n d t
        have := Title.tick_le t
        rcases pays_half h code' al' f cost t.pos with ⟨x, _⟩ | x
        · omega
        · exact .inr (.inr ⟨rfl, x⟩)
  | title h =>
    obtain ⟨code, al, x, hx, fit, time⟩ := h
    have tag := List.all_eq_true.1 Titles.tags_ok x hx
    simp only [Titles.tagOk, Bool.and_eq_true, decide_eq_true_eq] at tag
    by_cases far : 22 ≤ clock c.p.ram
    · obtain ⟨safe, step⟩ := clock_run (List.all_eq_true.1 K.titles x hx) code al fit far
      refine ⟨safe, fun n d t => .inl ?_⟩
      obtain ⟨code', al', ⟨y, hy, f, le⟩ | ⟨y, hy, f⟩⟩ := step n d t
      · obtain ⟨z, hz, rfl, next⟩ := Titles.mem_after hy
        refine .title ⟨code', al', z, hz, f, fun nz => ?_⟩
        obtain ⟨a, b⟩ := next nz
        have := time a
        omega
      · exact .new code' al' ⟨y, hy, f⟩
    · have zero : x.1 = 0 := Classical.byContradiction fun nz => by
        have := time nz; omega
      have mem : x ∈ Titles.rows.filter fun x => x.1 == 0 := List.mem_filter.2 ⟨hx, by simp [zero]⟩
      obtain ⟨safe, step⟩ := Titles.wait_run (fun k hk => List.all_eq_true.1 (K.demo k hk) x mem) K.tapes code fit (fit.ne tag.2) (by omega)
      refine ⟨safe, fun n d t => .inl ?_⟩
      rcases step n d t with e | e
      · exact .demo e
      · exact .home e
  | demo h =>
    obtain ⟨safe, step⟩ := tape_run h
    refine ⟨safe, fun n d t => .inl ?_⟩
    rcases step n d t with e | e
    · exact .demo e
    · exact .home e
  | home h =>
    obtain ⟨safe, step⟩ := home_run Titles.home h
    refine ⟨safe, fun n d t => .inl ?_⟩
    obtain ⟨m, ok, code', al', f⟩ := step n d t
    exact .title (Titles.begins_sound ok code' al' f)
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨safe, step⟩ := sweep_run (List.all_eq_true.1 Ended.news_ok r hr) code fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, h, cost, code', al', f⟩ := step n d t
    exact .inr (pays_load h t code' al' f cost)

private theorem done_fronts : ([0, 5] : List UInt8).all (fun v => ([0, 1] : List UInt8).all fun p => frontFits (doneG v p)) = true := by native_decide

/-- The first run after the last life. -/
theorem finished_run {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) {c : Plan.Core} (h : Finished v p c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Ended v d := by
  have hv : v ∈ ([0, 5] : List UInt8) := by simpa using hv
  have hp : p ∈ ([0, 1] : List UInt8) := by simpa using hp
  obtain ⟨safe, step⟩ := upload_run (List.all_eq_true.1 (List.all_eq_true.1 done_fronts v hv) p hp)
    (List.all_eq_true.1 (List.all_eq_true.1 Ended.first_ok v hv) p hp) h.code h.aligned h.fits h.bufs
  refine ⟨safe, fun n d t => ?_⟩
  obtain ⟨m, hm, _, code, fit, al⟩ := step n d t
  exact .over code al (among_sound hm fit)

/-- **From the end of a game to the next control**, for every deadline. The next start is at page 0 with 0 in `$762`; only if the other
player's halfway page was 5 can it be the halfway page. -/
theorem over_from {v p : UInt8} (hv : v = 0 ∨ v = 5) (hp : p = 0 ∨ p = 1) (T start : Nat) :
    Leg oneOne T (fun q c => start ≤ q ∧ Finished v p c)
      fun q c => start + 155 ≤ q ∧ (PageStart 0 c ∨ (v = 5 ∧ HalfRestart c)) := by
  refine level_of_pipe ?_
  refine Leg.comp (B := fun q c => Loads v (start + 155 - q) c) ?_ ?_
  · refine Leg.of_inv (fun q c => (start ≤ q ∧ Finished v p c) ∨ (start + 1 ≤ q ∧ Ended v c)) (fun _ _ h => .inl h) (fun q c _ h => ?_)
      fun q c n d _ h t _ => ?_
    · rcases h with h | h
      · exact (finished_run hv hp h.2).1
      · exact (ended_run hv h.2).1
    · have pos := t.pos
      rcases h with ⟨le, h⟩ | ⟨le, h⟩
      · exact .inl (.inr ⟨by omega, (finished_run hv hp h).2 n d t⟩)
      · rcases (ended_run hv h).2 n d t with x | x
        · exact .inl (.inr ⟨by omega, x⟩)
        · refine .inr (.inl (x.imp ?_ fun x => ⟨x.1, ?_⟩))
          · rintro ⟨a, b, r, hr, le', f⟩; exact ⟨a, b, r, hr, by omega, f⟩
          · obtain ⟨a, b, r, hr, le', f⟩ := x.2; exact ⟨a, b, r, hr, by omega, f⟩
  · rintro q c (h | ⟨e, h⟩)
    · exact (page_leg T (start + 155)).mono (A' := fun q c => On Smb.Bound.Sweep.Reload.rows (start + 155 - q) c) (fun _ _ h => h)
        (fun _ _ _ h => ⟨h.1, .inl h.2⟩) q c h
    · exact (half_leg T (start + 155)).mono (A' := fun q c => On HalfLoad.rows (start + 155 - q) c) (fun _ _ h => h)
        (fun _ _ _ h => ⟨h.1, .inr ⟨e, h.2⟩⟩) q c h

/-- **`$762` = 5.** The next start is at page 0, or the other player's at the halfway page. -/
theorem over_leg {p : UInt8} (hp : p = 0 ∨ p = 1) (start : Nat) : Leg oneOne 1910 (fun q c => start ≤ q ∧ Finished 5 p c)
    fun q c => start + 155 ≤ q ∧ (PageStart 0 c ∨ PageStart 5 c ∨ HalfRestart c) :=
  (over_from (.inr rfl) hp 1910 start).mono (fun _ _ h => h) fun _ _ _ h => ⟨h.1, h.2.imp id fun x => .inr x.2⟩

/-- **`$762` = 0.** The next start is at page 0, with 0 in `$762`. -/
theorem over_zero {p : UInt8} (hp : p = 0 ∨ p = 1) (start : Nat) : Leg oneOne 1910 (fun q c => start ≤ q ∧ Finished 0 p c)
    fun q c => start ≤ q ∧ PageStart 0 c :=
  (over_from (.inl rfl) hp 1910 start).mono (fun _ _ h => h) fun _ _ _ h =>
    ⟨by omega, h.2.resolve_right fun x => absurd x.1 (by decide)⟩

#print axioms over_from
#print axioms over_leg
#print axioms over_zero
end Smb.Level.Surface
