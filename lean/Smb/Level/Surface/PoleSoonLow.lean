import Smb.Level.Surface.PoleSoonGrab

/-! # How soon he can hold the flagpole: from the search to the paths (`PoleSoon.lean` says what is proved) -/
namespace Smb.Level.Surface.Soon
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleSoon Smb.Level.Play
open Smb.Exec.PoleRight (cells fill keys keyNo)
open Smb.Exec.PoleBase (Mode Way sv base risesOn beside bools)
open Smb.Bound.Opening33 (X stepX stopped)

/-- **No low grab within `r` frames.** -/
def Clear : Nat → Spot → Prop
  | 0, _ => True
  | r + 1, s => (∀ y m b, Presses s.foot s.hit y m b → ¬ LowHold m b) ∧ ∀ s', Goes s s' → Clear r s'

theorem reach_px {px : Int} (h : inReach px = true) : 3158 ≤ px ∧ px ≤ 3177 := by
  unfold inReach at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- One frame more is 2.5 pixels more. -/
theorem back {a : Int} {r : Nat} (lo : 50200 ≤ a) (hi : a ≤ 50528) (h : ∀ s : Spot, Placed s.foot → s.foot.p / 16 < a → Clear r s) (s : Spot)
    (pl : Placed s.foot) (p : s.foot.p / 16 < a - 40) : Clear (r + 1) s := by
  refine ⟨fun y m b mv g => ?_, fun s' g => h s' (pl.next g) ?_⟩
  · obtain ⟨ran, em⟩ := Round.treads_ran pl.sane mv.treads
    have vs := sv_small ran.speed
    have := reach_px g.place
    omega
  · rcases goes_far pl.sane g (by omega) with h | h <;> omega

theorem far_clear : ∀ r : Nat, r ≤ 8 → ∀ s : Spot, Placed s.foot → s.foot.p / 16 < far r → Clear r s := by
  intro r
  induction r with
  | zero => intro _ _ _ _; trivial
  | succ r ih =>
    intro hr s pl p
    unfold far at p ih
    exact back (a := 50528 - 40 * r) (by omega) (by omega) (ih (by omega)) s pl (by omega)

/-! ## The layers -/

theorem need_next {t : Tabs} {h u : HS} (hu : u ∈ succ t h) : need h.mode ≤ need u.mode + 1 := by
  rcases List.mem_append.1 hu with hu | hu
  · have : u.mode = h.mode := by
      unfold rests at hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> rfl
    rw [this]; omega
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨p, hp, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 hu
    show _ ≤ need none + 1
    generalize h.mode = m
    cases m with
    | none => decide
    | some m => cases m <;> decide
  · obtain ⟨⟨p, w⟩, hw, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨o, _, rfl⟩ := List.mem_map.1 hu
    have fw {l : List LX} (k : (p, w) ∈ fallWays l) : w.to = .falls ∨ w.to = .floor := by
      obtain ⟨_, _, k⟩ := List.mem_flatMap.1 k
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
      rcases k with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have key : need h.mode ≤ need (some w.to) + 1 := by
      obtain ⟨q, x, m, k⟩ := h
      unfold ways at hw
      cases m with
      | none =>
        simp only at hw
        split at hw
        · show need none ≤ _; rcases fw hw with e | e <;> rw [e] <;> decide
        · exact absurd hw List.not_mem_nil
      | some m =>
        cases m with
        | floor =>
          show need (some .floor) ≤ _
          rcases List.mem_append.1 hw with k | k <;> obtain ⟨_, _, e⟩ := List.mem_map.1 k <;> rw [← (Prod.mk.inj e).2]
          · decide
          · show _ ≤ need (some (if _ then _ else _)) + 1
            split <;> decide
        | falls => show need (some .falls) ≤ _; rcases fw hw with e | e <;> rw [e] <;> decide
        | f1 => show need (some .f1) ≤ _; obtain ⟨_, _, e⟩ := List.mem_map.1 hw; rw [← (Prod.mk.inj e).2]; decide
        | s1 => show need (some .s1) ≤ _; obtain ⟨_, _, e⟩ := List.mem_map.1 hw; rw [← (Prod.mk.inj e).2]; decide
        | f2 => exact absurd hw List.not_mem_nil
        | s2 => exact absurd hw List.not_mem_nil
    have most : need h.mode ≤ need (some .falls) + 1 := by
      generalize h.mode = m
      cases m with
      | none => decide
      | some m => cases m <;> decide
    unfold after
    simp only
    split
    · exact most
    · exact key

theorem low_mode {s : Spot} {h : HS} (pl : Placed s.foot) (se : Sees s.foot s.hit h) {y : X} {m : Int} {b : AirS} (mv : Presses s.foot s.hit y m b)
    (g : LowHold m b) : h.mode = some .s2 ∧ low tt h = true := by
  have e := (rises_to se.row pl.level pl.quick mv g.height.2 g.up).2 g.height.1
  refine ⟨e, ?_⟩
  have t := over_at pl.sane pl.level se mv g.height.2
  have r := g.place
  obtain ⟨ran, em⟩ := Round.treads_ran pl.sane mv.treads
  have hq := se.q
  unfold over at t; rw [e] at t
  unfold low; rw [e]
  refine Bool.and_eq_true_iff.2 ⟨by decide, List.any_eq_true.2 ⟨_, t, ?_⟩⟩
  have : (h.q + sv (cells (ofX y)).v) / 16 = m / 256 := by show (h.q + sv y.v) / 16 = _; omega
  rw [this]; exact r

theorem layer_facts {T : Nat → Int} {r : Nat} {h h' : ByteArray} (ok : Exec.PoleSoon.stepOk tt rk T r h h' = true) {s : HS} (i : inSet rk h s = true) (kx : s.x ∈ keys) :
    low tt s = false ∧ ∀ u ∈ succ tt s, drop T r u = true ∨ inSet rk h' u = true := by
  have i' := i
  unfold inSet at i'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at i'
  obtain ⟨⟨⟨a, b⟩, c⟩, _⟩ := i'
  have w : (wide : Int) = 560 := rfl
  unfold Exec.PoleSoon.stepOk at ok
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok s.q
    (List.mem_map.2 ⟨(s.q - lo).toNat, List.mem_range.2 (by omega), by omega⟩)) s.x kx) s.mode
    (by cases s.mode with
        | none => decide
        | some m => cases m <;> decide)) s.hit (by
      have : s.hit = 0 ∨ s.hit = 1 ∨ s.hit = 2 ∨ s.hit = 3 ∨ s.hit = 4 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> decide)
  have e : (⟨s.q, s.x, s.mode, s.hit⟩ : HS) = s := rfl
  simp only [e, i, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at this
  exact this

/-- **From a layer to the paths.** -/
theorem run {T : Nat → Int} {R : Nat} {L : List ByteArray} (C : Checked T R L)
    (H : ∀ r ≤ R, ∀ s : Spot, Placed s.foot → s.foot.p / 16 < T r → Clear r s) (R8 : R ≤ 8) :
    ∀ r ≤ R, ∀ s : Spot, ∀ h : HS, Placed s.foot → Sees s.foot s.hit h → h.q + 40 * r < 51100 → (drop T r h = true ∨ inSet rk (L[r]!) h = true) → Clear r s := by
  intro r
  induction r with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ r ih =>
    intro hr s h pl se near k
    by_cases far0 : h.q < T (r + 1)
    · exact H (r + 1) hr s pl (by rw [← se.q]; exact far0)
    have facts : low tt h = false ∧ ∀ u ∈ succ tt h, drop T r u = true ∨ inSet rk (L[r]!) u = true ∨ r < need u.mode := by
      rcases k with k | k
      · unfold drop at k
        simp only [Bool.or_eq_true, decide_eq_true_eq, far0, or_false] at k
        refine ⟨?_, fun u hu => .inr (.inr (by have := need_next hu; omega))⟩
        cases e : low tt h
        · rfl
        · unfold low at e
          have : h.mode = some .s2 := by simpa using (Bool.and_eq_true_iff.1 e).1
          rw [this] at k; exact absurd k (by show ¬ r + 1 < 1; omega)
      · have f := layer_facts (C.step r (by omega)) k (by rw [se.x]; exact pl.sane.key)
        exact ⟨f.1, fun u hu => (f.2 u hu).imp id .inl⟩
    refine ⟨fun y m b mv g => ?_, fun s' g => ?_⟩
    · have := (low_mode pl se mv g).2
      rw [facts.1] at this; exact absurd this (by decide)
    · have pl' := pl.next g
      have hq := se.q
      rcases sees_next pl.sane pl.level se (by omega) g with f | ⟨u, hu, se'⟩
      · exact far_clear r (by omega) s' pl' (by unfold far; omega)
      · rcases goes_far pl.sane g (by omega) with f | f
        · refine ih (by omega) s' u pl' se' (by rw [se'.q]; omega) ?_
          rcases facts.2 u hu with a | a | a
          · exact .inl a
          · exact .inr a
          · exact .inl (by unfold drop; simp [a])
        · exact far_clear r (by omega) s' pl' (by unfold far; omega)

theorem from_start {T : Nat → Int} {R : Nat} {L : List ByteArray} (C : Checked T R L)
    (H : ∀ r ≤ R, ∀ s : Spot, Placed s.foot → s.foot.p / 16 < T r → Clear r s) (R8 : R ≤ 8) (lowT : 50248 ≤ T R) (s : Spot) (pl : Placed s.foot)
    (p : s.foot.p / 16 < 50488) : Clear R s := by
  by_cases f : s.foot.p / 16 < T R
  · exact H R (Nat.le_refl R) s pl f
  obtain ⟨t, is⟩ := pl.row
  let h : HS := ⟨s.foot.p / 16, cells (ofX s.foot.x), t, 4⟩
  refine run C H R8 R (Nat.le_refl R) s h pl ⟨rfl, rfl, is, .inl rfl⟩ (by show s.foot.p / 16 + 40 * (R : Int) < 51100; omega) ?_
  by_cases n : R < need t
  · left; unfold drop; simp [h, n]
  · refine C.start h ?_
    have w : (wide : Int) = 560 := rfl
    have lo' : lo = 50248 := rfl
    refine List.mem_flatMap.2 ⟨s.foot.p / 16, List.mem_filter.2 ⟨List.mem_map.2 ⟨(s.foot.p / 16 - lo).toNat, List.mem_range.2 (by omega), by omega⟩,
      by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩, List.mem_flatMap.2 ⟨t, ?_, ?_⟩⟩
    · cases t with
      | none => decide
      | some m => cases m <;> decide
    · rw [ite_eq_right n]
      exact List.mem_map.2 ⟨_, pl.sane.key, rfl⟩

/-- From anywhere below pixel 3155.5: no low grab in the next 4 frames. -/
theorem clear4 : ∀ s : Spot, Placed s.foot → s.foot.p / 16 < 50488 → Clear 4 s :=
  from_start checked4.2 (fun r hr => far_clear r (by omega)) (by decide) (by decide)

/-- **Nor in the next 7.** -/
theorem clear7 : ∀ s : Spot, Placed s.foot → s.foot.p / 16 < 50488 → Clear 7 s := by
  have c5 := back (by decide) (by decide) clear4
  have c6 := back (by decide) (by decide) c5
  have c7 := back (by decide) (by decide) c6
  refine from_start checked7 (fun r hr s pl p => ?_) (by decide) (by decide)
  by_cases h : r < 4
  · exact far_clear r (by omega) s pl (by unfold farther at p; rw [ite_eq_left h] at p; exact p)
  · unfold farther at p; rw [ite_eq_right h] at p
    have : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact clear4 s pl (by omega)
    · exact c5 s pl (by omega)
    · exact c6 s pl (by omega)
    · exact c7 s pl (by omega)

/-- **From below pixel 3153 not in the next 8.** -/
theorem clear8 : ∀ s : Spot, Placed s.foot → s.foot.p / 16 < 50448 → Clear 8 s := back (by decide) (by decide) clear7

/-! ## Along a path -/

theorem Clear.path {r : Nat} {w : Nat → Spot} (c : Clear r (w 0)) {n : Nat} (hn : n < r) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) {y : X} {m : Int}
    {b : AirS} (mv : Presses (w n).foot (w n).hit y m b) : ¬ LowHold m b := by
  induction n generalizing r w with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact c.1 y m b mv
  | succ n ih =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact ih (w := fun i => w (i + 1)) (c.2 _ (path 0 (by omega))) (by omega) (fun i hi => path (i + 1) (by omega)) mv

/-- **From below pixel 3155.5** (so from 3155 * 256 or less) a low grab is in frame 8 at the earliest: 7 frames came before it. -/
theorem low_grab_8 {w : Nat → Spot} (start : Placed (w 0).foot) (place : (w 0).foot.p < 807808) {n : Nat} (path : ∀ i, i < n → Goes (w i) (w (i + 1)))
    {y : X} {m : Int} {b : AirS} (mv : Presses (w n).foot (w n).hit y m b) (g : LowHold m b) : 7 ≤ n := by
  refine Nat.le_of_not_lt fun h => (clear7 _ start (by omega)).path h path mv g

/-- **From below pixel 3153** a low grab is in frame 9 at the earliest. -/
theorem low_grab_9 {w : Nat → Spot} (start : Placed (w 0).foot) (place : (w 0).foot.p < 807168) {n : Nat} (path : ∀ i, i < n → Goes (w i) (w (i + 1)))
    {y : X} {m : Int} {b : AirS} (mv : Presses (w n).foot (w n).hit y m b) (g : LowHold m b) : 8 ≤ n := by
  refine Nat.le_of_not_lt fun h => (clear8 _ start (by omega)).path h path mv g

/-- **At any height**, by 40 a frame: from below 3158 - 2.5 * (n + 1) pixels the pole is not in reach in frame `n + 1`. -/
theorem no_grab_far {n : Nat} (hn : n < 8) : ∀ {w : Nat → Spot}, Placed (w 0).foot → (w 0).foot.p / 16 < 50528 - 40 * (n + 1) →
    (∀ i, i < n → Goes (w i) (w (i + 1))) → ∀ {y : X} {m : Int} {b : AirS}, Presses (w n).foot (w n).hit y m b → inReach (m / 256) = false := by
  induction n with
  | zero =>
    intro w pl p _ y m b mv
    cases e : inReach (m / 256)
    · rfl
    · obtain ⟨ran, em⟩ := Round.treads_ran pl.sane mv.treads
      have vs := sv_small ran.speed
      have := reach_px e
      omega
  | succ n ih =>
    intro w pl p path y m b mv
    have g := path 0 (by omega)
    refine ih (by omega) (w := fun i => w (i + 1)) (pl.next g) ?_ (fun i hi => path (i + 1) (by omega)) mv
    have := goes_far pl.sane g (by omega)
    show (w (0 + 1)).foot.p / 16 < _
    omega

/-- **From below pixel 3155.5 he does not hold the pole in frame 1**, however high up. -/
theorem any_grab_2 {w : Nat → Spot} (start : Placed (w 0).foot) (place : (w 0).foot.p < 807808) {n : Nat} (path : ∀ i, i < n → Goes (w i) (w (i + 1)))
    {y : X} {m : Int} {b : AirS} (mv : Presses (w n).foot (w n).hit y m b) (g : inReach (m / 256) = true) : 1 ≤ n := by
  refine Nat.le_of_not_lt fun h => ?_
  obtain rfl : n = 0 := by omega
  have := no_grab_far (by decide) start (by omega) path mv
  rw [this] at g; exact absurd g (by decide)

#print axioms low_grab_8
#print axioms low_grab_9
#print axioms any_grab_2
end Smb.Level.Surface.Soon
