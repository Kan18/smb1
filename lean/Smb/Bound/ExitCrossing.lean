import Smb.Bound.ExitLaunchCheck

/-!
# The exit pipe's crossing: 233 moving runs, over an abstract step

From the exit pipe's control start, moving the progress measure `P` on by 137,984 (from `X` 2,616 to the
pole's column at `X` 3,155, in 1/256 px) takes at least 233 **moving runs**. Idle runs (a pause, a frozen
engine) are not counted.

Everything about the game is abstract here: a state type `G`, a measure `P : G → Nat`, a view
`view : G → Smb.Movement.S` into the launch model's state, and a path `g 0, …, g n` whose run `k` (from
`g k` to `g (k+1)`) is moving when `mv k`. The two links are named hypotheses:

* `SpeedLink`: a moving run raises `P` by at most 640, an idle run doesn't raise it. The path given to it
  stops before a milestone run (pipe exit, grab), which can move further.
* `LaunchLink`: in the first 34 moving runs, while `P` is within 20 pixels behind the start and the run
  can still beat the launch table's bound, a moving run's view is a `Movement` step of the one before,
  and `P` moves by that step's `delta`; an idle run changes neither.

`speed_le` telescopes 640 an update over moving runs, as `LocalBound/HorizontalDistance.distance_bound` does.

The table uses the original launch verifier with the pre-movement walk-off threshold.
See ExitLaunchCheck.
-/
namespace Smb.Bound.ExitCrossing
open Smb.Movement

/-- Moving runs among the first `k` runs. -/
def moving (mv : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => moving mv k + if mv k then 1 else 0

theorem moving_succ (mv : Nat → Bool) (k : Nat) : moving mv (k + 1) = moving mv k + if mv k then 1 else 0 := rfl

theorem moving_mono (mv : Nat → Bool) {a b : Nat} (h : a ≤ b) : moving mv a ≤ moving mv b := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have := ih (by omega); rw [moving_succ]; split <;> omega
    · obtain rfl : a = b + 1 := by omega
      exact Nat.le_refl _

theorem moving_le (mv : Nat → Bool) (k : Nat) : moving mv k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [moving_succ]; split <;> omega

/-- Moving counts go up one at a time, so every value up to `moving mv n` is taken. -/
theorem moving_hits (mv : Nat → Bool) (n m : Nat) (h : m ≤ moving mv n) :
    ∃ K, K ≤ n ∧ moving mv K = m ∧ ∀ k, k < K → moving mv k < m := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, by simp [moving] at h ⊢; omega, fun k hk => by omega⟩
  | succ n ih =>
    by_cases hm : m ≤ moving mv n
    · obtain ⟨K, h1, h2, h3⟩ := ih hm
      exact ⟨K, by omega, h2, h3⟩
    · refine ⟨n + 1, Nat.le_refl _, ?_, fun k hk => ?_⟩
      · rw [moving_succ] at h ⊢; split at h <;> split <;> omega
      · have := moving_mono mv (show k ≤ n by omega); omega

/-- The first index with a property (`StartRun.exists_first`). -/
theorem exists_first {Q : Nat → Prop} (n : Nat) (h : ∃ m, m ≤ n ∧ Q m) : ∃ m, m ≤ n ∧ Q m ∧ ∀ k, k < m → ¬ Q k := by
  induction n with
  | zero =>
    obtain ⟨m, h1, h2⟩ := h
    exact ⟨m, h1, h2, fun k hk => by omega⟩
  | succ n ih =>
    by_cases hc : ∃ m, m ≤ n ∧ Q m
    · obtain ⟨m, h1, h2, h3⟩ := ih hc
      exact ⟨m, by omega, h2, h3⟩
    · obtain ⟨m, h1, h2⟩ := h
      refine ⟨m, h1, h2, fun k hk hp => hc ⟨k, ?_, hp⟩⟩
      have : m ≠ n + 1 ∨ m = n + 1 := by omega
      rcases this with h3 | h3
      · exact absurd ⟨m, by omega, h2⟩ hc
      · omega

/-! ## The two links -/

/-- **The speed link** on the path `g 0 … g n`: a moving run raises `P` by at most 640 (2.5 px), an
idle run does not raise it. -/
def SpeedLink {G : Type} (P : G → Nat) (g : Nat → G) (mv : Nat → Bool) (n : Nat) : Prop :=
  ∀ k, k < n → P (g (k + 1)) ≤ P (g k) + if mv k then 640 else 0

/-- **The launch link** on the path, in `exit_launch_bound'`'s restricted form: at a run `k` among the
first 34 moving runs, while `P` is no more than 20 px (5,120) behind the start and the run can still
beat the table's 11,024 at the speed limit, a moving run is a step of `Movement` (`exitPipeMode`) from the
view, and `P` moves by its `delta`; an idle run changes neither the view nor `P`. -/
def LaunchLink {G : Type} (P : G → Nat) (view : G → S) (g : Nat → G) (mv : Nat → Bool) (n : Nat) : Prop :=
  ∀ k, k < n → moving mv k < 34 →
    P (g 0) ≤ P (g k) + 5120 → P (g 0) + 11024 < P (g k) + 640 * (34 - moving mv k) →
    if mv k then
      ∃ o : Frame, o.allowed exitPipeMode (view (g k)) ((P (g k) : Int) - P (g 0)) ∧
        view (g (k + 1)) = nextS exitPipeMode o (view (g k)) ∧
        (P (g (k + 1)) : Int) = P (g k) + delta exitPipeMode o (view (g k))
    else view (g (k + 1)) = view (g k) ∧ P (g (k + 1)) = P (g k)

/-! ## The speed limit over moving runs -/

/-- `P` rises by at most 640 a moving run (`HorizontalDistance.distance_bound`). -/
theorem speed_le {G : Type} {P : G → Nat} {g : Nat → G} {mv : Nat → Bool} {n : Nat} (hs : SpeedLink P g mv n)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ n) : P (g b) ≤ P (g a) + 640 * (moving mv b - moving mv a) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h' | h'
    · have h1 := ih (by omega) (by omega)
      have h2 := hs b (by omega)
      have h3 := moving_mono mv (show a ≤ b by omega)
      rw [moving_succ]
      split at h2 <;> simp_all <;> omega
    · obtain rfl : a = b + 1 := by omega
      omega

/-! ## The launch on the pipe's top -/

/-- The moving runs among the first `k`, when each follows the model, are a run of the model
(`StartRun.follows_run`, idle runs skipped). -/
theorem launch_list {G : Type} {P : G → Nat} {view : G → S} {g : Nat → G} {mv : Nat → Bool} {n : Nat}
    (hl : LaunchLink P view g mv n) (k : Nat) (hk : k ≤ n)
    (hq : ∀ j, j < k → moving mv j < 34 ∧ P (g 0) ≤ P (g j) + 5120 ∧
      P (g 0) + 11024 < P (g j) + 640 * (34 - moving mv j)) :
    ∃ l : List Frame, l.length = moving mv k ∧ RunOk exitPipeMode l (view (g 0)) 0 ∧
      (run exitPipeMode l (view (g 0)) 0).1 = view (g k) ∧
      (P (g 0) : Int) + (run exitPipeMode l (view (g 0)) 0).2 = P (g k) := by
  induction k with
  | zero => exact ⟨[], rfl, trivial, rfl, by simp [run]⟩
  | succ k ih =>
    obtain ⟨l, hlen, ha, h1, h2⟩ := ih (by omega) (fun j hj => hq j (by omega))
    obtain ⟨q1, q2, q3⟩ := hq k (by omega)
    have hk' := hl k (by omega) q1 q2 q3
    by_cases hm : mv k = true
    · simp only [hm, ite_true] at hk'
      obtain ⟨o, h0, h3, h4⟩ := hk'
      refine ⟨l ++ [o], by simp [hlen, moving_succ, hm], ?_, ?_, ?_⟩
      · refine runOk_append _ _ _ _ 0 ha ?_
        have h5 : (run exitPipeMode l (view (g 0)) 0).2 = (P (g k) : Int) - P (g 0) := by omega
        rw [h1, h5]
        exact ⟨h0, trivial⟩
      · simp only [run_append, run, h1]
        exact h3.symm
      · simp only [run_append, run, h1]
        omega
    · simp only [hm, Bool.false_eq_true, ite_false] at hk'
      refine ⟨l, by simp [hlen, moving_succ, hm], ha, ?_, ?_⟩
      · rw [h1, hk'.1]
      · rw [hk'.2]; exact h2

/-- **The launch**: once 34 moving runs have passed (at `K`), `P` is at most 11,024 past the start
(`SurfaceEdges.exit_launch_bound'`). -/
theorem launch_le {G : Type} {P : G → Nat} {view : G → S} {g : Nat → G} {mv : Nat → Bool} {n : Nat}
    (hs : SpeedLink P g mv n) (hl : LaunchLink P view g mv n) (h0 : view (g 0) = exitStart)
    {K : Nat} (hK : K ≤ n) (hK34 : moving mv K = 34) (hfirst : ∀ k, k < K → moving mv k < 34) :
    P (g K) ≤ P (g 0) + 11024 := by
  let Q : Nat → Prop := fun k => P (g 0) ≤ P (g k) + 5120 ∧ P (g 0) + 11024 < P (g k) + 640 * (34 - moving mv k)
  have hv : speedOk (view (g 0)).v = true := by rw [h0]; decide
  by_cases hall : ∀ k, k < K → Q k
  · obtain ⟨l, hlen, ha, _, h2⟩ := launch_list hl K hK (fun j hj => ⟨hfirst j hj, (hall j hj).1, (hall j hj).2⟩)
    rw [h0] at ha h2
    have := exitPipe_launch_bound l (by rw [hlen, hK34]) ha
    omega
  · -- the first run that is off the track or can no longer win
    have hex : ∃ k, k < K ∧ ¬ Q k := by
      simp only [Classical.not_forall] at hall
      obtain ⟨k, hk1, hk2⟩ := hall
      exact ⟨k, hk1, hk2⟩
    obtain ⟨k, _, ⟨hk1, hk2⟩, hmin⟩ := exists_first (Q := fun k => k < K ∧ ¬ Q k) K
      (by obtain ⟨k, h1, h2⟩ := hex; exact ⟨k, by omega, h1, h2⟩)
    have hb : ∀ j, j < k → Q j := fun j hj => by
      by_cases hc : Q j
      · exact hc
      · exact absurd ⟨by omega, hc⟩ (hmin j hj)
    have h4 := speed_le hs (show k ≤ K by omega) hK
    rw [hK34] at h4
    have hmk := hfirst k hk1
    by_cases hq1 : P (g 0) ≤ P (g k) + 5120
    · -- still near the track: the speed limit from here can't pass the bound
      have hq2 : ¬ (P (g 0) + 11024 < P (g k) + 640 * (34 - moving mv k)) := fun h => hk2 ⟨hq1, h⟩
      omega
    · -- 20 px behind the start: getting there took at least 9 moving runs of the model
      obtain ⟨l, hlen, _, _, h2⟩ := launch_list hl k (by omega)
        (fun j hj => ⟨hfirst j (by omega), (hb j hj).1, (hb j hj).2⟩)
      have h3 := (run_le exitPipeMode l _ 0 hv).2
      rw [hlen] at h3
      omega

/-! ## The crossing -/

/-- **233 moving runs** to move `P` on by 137,984 from the exit pipe's control start
(`SurfaceEdges.exit_crossing'`, frames replaced by moving runs). -/
theorem exit_crossing {G : Type} (P : G → Nat) (view : G → S) (g : Nat → G) (mv : Nat → Bool) (n : Nat)
    (hs : SpeedLink P g mv n) (hl : LaunchLink P view g mv n) (h0 : view (g 0) = exitStart)
    (hd : P (g 0) + 137984 ≤ P (g n)) : 233 ≤ moving mv n := by
  by_cases h34 : 34 ≤ moving mv n
  · obtain ⟨K, hK, hK34, hfirst⟩ := moving_hits mv n 34 h34
    have h1 := launch_le hs hl h0 hK hK34 hfirst
    have h2 := speed_le hs hK (Nat.le_refl n)
    rw [hK34] at h2
    omega
  · have h2 := speed_le hs (Nat.zero_le n) (Nat.le_refl n)
    simp only [moving, Nat.sub_zero] at h2
    omega

end Smb.Bound.ExitCrossing

#print axioms Smb.Bound.ExitCrossing.exit_crossing
