import Smb.Bound.SweepTitles0
import Smb.Bound.SweepTitles1
import Smb.Bound.SweepTitles2
import Smb.Bound.SweepTitles3
import Smb.Bound.SweepTitlesDemo0
import Smb.Bound.SweepTitlesDemo1
import Smb.Bound.SweepTitlesDemo2
import Smb.Bound.SweepTitlesDemo3
import Smb.Bound.SweepTapeAll
import Smb.Bound.SweepFirst0
import Smb.Bound.SweepFirst1
import Smb.Bound.SweepFirst2
import Smb.Bound.SweepFirst3
import Smb.Bound.SweepFirst4
import Smb.Bound.SweepFirst5
import Smb.Bound.SweepTitlesLeg
import Smb.Bound.SweepAll

/-!
# From power-on to the first control, at any time

`before_first`: from the first handler run on, whatever is pressed and however long the title is left alone, every handler run is
safe until the first normal control. That is the start of 1-1 with a fresh game (`FreshStart`), at charge 163 or later.
There is no bound on the deadline: the menu, the demo, the resets out of it and the load are closed sets of masks.
-/
namespace Smb.Level.Title
open Smb.Plan Smb.Level Smb.Level.Pipe Smb.Bound.Sweep Smb.Bound.Sweep.Titles

theorem pieces {α : Type} {f : α → Bool} {l : List α} {n : Nat} (h : (l.take n).all f = true) (h' : (l.drop n).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, h, h']; rfl

section
attribute [local irreducible] rows First.rows

theorem titles_all : rows.all titleOk = true := by
  have h := checked0
  rw [List.drop_zero] at h
  refine pieces h (pieces checked1 ?_)
  rw [List.drop_drop]
  refine pieces checked2 ?_
  rw [List.drop_drop]
  have e : rows.drop (10 + 10 + 10) = (rows.drop 30).take 10 := (List.take_of_length_le (by rw [List.length_drop, size]; decide)).symm
  rw [e]; exact checked3
where size : rows.length = 40 := by native_decide

theorem load_all : First.rows.all (loadOk (settles First.rows)) = true := by
  have h := First.checked0
  rw [List.drop_zero] at h
  refine pieces h (pieces First.checked1 ?_)
  rw [List.drop_drop]
  refine pieces First.checked2 ?_
  rw [List.drop_drop]
  refine pieces First.checked3 ?_
  rw [List.drop_drop]
  refine pieces First.checked4 ?_
  rw [List.drop_drop]
  exact First.checked5
end

theorem checked : AllChecks where
  titles := titles_all
  demo
    | 0, _ => demo0
    | 1, _ => demo1
    | 2, _ => demo2
    | 3, _ => demo3
    | k + 4, h => absurd h (by omega)
  tapes := tapes
  load := load_all

/-! ## Between two goals with the same assumption on the emulator -/

variable {S S' : Spec}

theorem clean_weaken (ok : ∀ r, S.ok r = true → S'.ok r = true) {δ : Type} [Device δ] {t : Mach δ} {k : Nat} (h : S.Clean t k) :
    S'.Clean t k := fun j le => ok _ (h j le)

theorem leg_weaken (out : ∀ r, S'.out r = false → S.out r = false) (ok : ∀ r, S.ok r = true → S'.ok r = true) {T : Nat} {A E : Cls}
    (h : Leg S' T A E) : Leg S T A E := by
  intro q₀ c₀ a q c path lt ne
  have path' : Until S' E q₀ c₀ q c := by
    clear lt ne
    induction path with
    | start => exact .start
    | tick _ ne t ih =>
      obtain ⟨δ, i, t, k, e, done, clean, rest⟩ := t
      exact .tick ih ne ⟨δ, i, t, k, e, done, clean_weaken ok clean, rest⟩
  intro δ _ t e k i cl
  obtain ⟨a, b, o⟩ := h q₀ c₀ a q c path' lt ne δ t e k i (clean_weaken ok cl)
  exact ⟨a, b, out _ o⟩

/-! ## The first control -/

/-- No control before charge 163, on any path from the first handler run. -/
theorem no_control {c d : Plan.Core} {q k : Nat} {E : Cls} (h : Seed initialLayer q c) (path : Until pipeSpec E q c k d)
    (hit : control d.p.ram) : 163 ≤ k := by
  obtain ⟨rfl, code, al, cov⟩ := h
  have up : UpTo pipeSpec NotControllable 163 c := (Batches.total pipeSpec (fun _ z => z) 0 (future_zero _ _ _)).1 c code al cov
  exact Nat.le_of_not_gt fun early => (up (.of_until path) early).2 hit

theorem seeded {q : Nat} {c : Plan.Core} (h : Seed initialLayer q c) : Before c := by
  obtain ⟨_, code, al, x, hx, fit⟩ := h
  obtain rfl : x = cold := List.mem_singleton.1 hx
  exact seed_before code al fit

/-- **From power-on to the first control, for any deadline.** -/
theorem before_start (T : Nat) (S : Spec) (out : ∀ r, pipeSpec.out r = false → S.out r = false)
    (ok : ∀ r, S.ok r = true → pipeSpec.ok r = true) : Leg S T (Seed initialLayer) (Arrived 163 FreshStart) := by
  refine leg_weaken out ok ?_
  have leg : Leg pipeSpec T (Seed initialLayer) (fun _ c => FreshStart c) :=
    Leg.of_inv (fun _ c => Before c) (fun _ _ h => seeded h) (fun _ _ _ h => (before_run checked h).1)
      fun _ _ n d _ h t _ => (before_run checked h).2 n d t
  intro q₀ c₀ h q c path lt ne
  have lift : ∀ {q c}, Until pipeSpec (Arrived 163 FreshStart) q₀ c₀ q c → Until pipeSpec (fun _ c => FreshStart c) q₀ c₀ q c := by
    intro q c path
    induction path with
    | start => exact .start
    | tick p ne t ih => exact .tick ih (ne.imp id fun ne e => ne ⟨no_control h p e.landing.controls, e⟩) t
  exact leg q₀ c₀ h q c (lift path) lt (ne.imp id fun ne e => ne ⟨no_control h path e.landing.controls, e⟩)

/-- The same for the goal of the level: 1-1 is not left before control. -/
theorem before_start_level (T : Nat) : Leg oneOne T (Seed initialLayer) (Arrived 163 FreshStart) :=
  before_start T oneOne (fun _ h => (Bool.or_eq_false_iff.1 h).1) fun _ h => h

#print axioms before_start
#print axioms before_start_level
end Smb.Level.Title
