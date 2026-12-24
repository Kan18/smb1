import Smb.Bound.SweepOver0
import Smb.Bound.SweepOver1
import Smb.Bound.SweepTitle0
import Smb.Bound.SweepTitle1
import Smb.Bound.SweepTitle2
import Smb.Bound.SweepClock

/-!
# From the screens of the game over to the next load

The masks of `SweepOverMasks` as an invariant (`Lost`). The title needs a clock: 552 less the charges so far.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe

namespace Over

section
attribute [local irreducible] screens titles news overs

theorem screens_all : screens.all (overOk overs) = true := join (n := 16) (by have h := screens0; rwa [List.drop_zero] at h) screens1

theorem titles_all : titles.all (clockOk titles news) = true :=
  join (n := 16) (by have h := titles0; rwa [List.drop_zero] at h) (join (n := 16) titles1 (by rw [List.drop_drop]; exact titles2))
end

/-- `InitializeGame`: a title mask, with the timer of the demo at its start. -/
def zeroOk (r : Node) : Bool :=
  entryOk r && sweeps (fun m => among titles (entry m.node.g) && eqByte (entry m.node.g).g 0x7A2 24) (tuned (melody silent) overOrd) 60000 r

theorem zeros_all : zeros.all zeroOk = true := by native_decide
theorem turns_all : turns.all (turnOk Reload.rows) = true := by native_decide
theorem news_all : news.all (fun r => entryOk r && newOk Reload.rows r) = true := by native_decide

end Over

/-- A handler run from a mask with one sweep. -/
theorem sweep_run {post : Mark → Bool} {ord : Order} {fuel : Nat} {r : Node} (ok : sweeps post ord fuel r = true) {c : Plan.Core}
    (code : Code cart c.p) (fit : Fits r c.p) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → ∃ m, post m = true ∧ (m.seen = true → n = 2) ∧ Code cart d.p ∧ Aligned d ∧
      Fits (entry m.node.g) d.p := by
  obtain ⟨chk, post⟩ := sweeps_check ok
  constructor
  · intro δ _ t e k inside _
    subst e
    obtain ⟨safe, quiet, reg, _⟩ := handlerWith chk t code fit k inside
    exact ⟨safe, reg, quiet⟩
  · rintro n d ⟨δ, _, t, k, rfl, done, _, rfl, price⟩
    obtain ⟨_, _, _, ret⟩ := handlerWith chk t code fit k done.1
    obtain ⟨m, b⟩ := ret done.2
    refine ⟨m, post m b.mem, fun h => ?_, b.code, b.aligned, b.fit⟩
    rcases price with x | x
    · exact (x.2 (b.price h)).elim
    · exact x.1

theorem among_sound {l : List Node} {n : Node} {p : Plain} (h : among l n = true) (fit : Fits n p) : ∃ y ∈ l, Fits y p := by
  obtain ⟨y, hy, s⟩ := List.any_eq_true.1 h
  simp only [inside, Bool.and_eq_true] at s
  exact ⟨y, hy, fit.mono s.2⟩

/-- Charge `q`, between the last life and the next level load, or in this load. -/
inductive Lost (q : Nat) (c : Plan.Core) : Prop
  | over (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Over.overs, Fits r c.p)
  | title (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Over.titles, Fits r c.p) (time : 552 ≤ q + clock c.p.ram)
  | new (code : Code cart c.p) (al : Aligned c) (fit : ∃ r ∈ Over.news, Fits r c.p)
  | load (on : On Reload.rows 0 c)

theorem pays_lost {m : Mark} (h : pays Reload.rows 0 m = true) {q n : Nat} {d : Plan.Core} (code : Code cart d.p) (al : Aligned d)
    (fit : Fits (entry m.node.g) d.p) (cost : m.seen = true → n = 2) (pos : 0 < n) : Lost q d ∨ Restart d := by
  rcases pays_sound h code al fit cost pos with x | x
  · exact .inr x.2
  · rw [Nat.zero_sub] at x; exact .inl (.load x)

/-- **One handler run.** -/
theorem lost_run {q : Nat} {c : Plan.Core} (early : q < 530) (late : 48 ≤ q) (h : Lost q c) :
    Safe pipeSpec c ∧ ∀ n d, Tick pipeSpec c n d → Lost (q + n) d ∨ Restart d := by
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
      · have ok := List.all_eq_true.1 Over.zeros_all r hr
        simp only [Over.zeroOk, Bool.and_eq_true] at ok
        obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
        refine ⟨safe, fun n d t => ?_⟩
        obtain ⟨m, h, _, code', al', f⟩ := step n d t
        simp only [Bool.and_eq_true] at h
        refine .inl (.title code' al' (among_sound h.1 f) ?_)
        rw [clock, f.byte h.2, show (24 : UInt8).toNat = 24 from rfl]; omega
    · have ok := List.all_eq_true.1 Over.turns_all r hr
      simp only [turnOk, Bool.and_eq_true] at ok
      obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
      refine ⟨safe, fun n d t => ?_⟩
      obtain ⟨m, h, cost, code', al', f⟩ := step n d t
      exact pays_lost h code' al' f cost t.pos
  | title code al fit time =>
    obtain ⟨r, hr, fit⟩ := fit
    obtain ⟨safe, step⟩ := clock_run (List.all_eq_true.1 Over.titles_all r hr) code al fit (by omega)
    refine ⟨safe, fun n d t => .inl ?_⟩
    obtain ⟨code', al', ⟨x, hx, f, le⟩ | ⟨x, hx, f⟩⟩ := step n d t
    · have := t.pos
      exact .title code' al' ⟨x, hx, f⟩ (by omega)
    · exact .new code' al' ⟨x, hx, f⟩
  | new code al fit =>
    obtain ⟨r, hr, fit⟩ := fit
    have ok := List.all_eq_true.1 Over.news_all r hr
    simp only [newOk, Bool.and_eq_true] at ok
    obtain ⟨safe, step⟩ := sweep_run ok.2 code fit
    refine ⟨safe, fun n d t => ?_⟩
    obtain ⟨m, h, cost, code', al', f⟩ := step n d t
    exact pays_lost h code' al' f cost t.pos
  | load on =>
    obtain ⟨code, al, r, hr, _, fit⟩ := on
    obtain ⟨safe, step⟩ := row_run (List.all_eq_true.1 Reload.valid r hr) code al fit
    refine ⟨safe, fun n d t => ?_⟩
    rcases step n d t with ⟨_, y⟩ | ⟨x, y, r', hr', _, z⟩
    · exact .inr y
    · exact .inl (.load ⟨x, y, r', hr', Nat.zero_le _, z⟩)

end Smb.Bound.Sweep
