import Smb.Exec.PoleSoonNinth
import Smb.Level.Surface.PoleNinth

/-!
# The low grabs of the ninth run

`grab_ninth`: from below pixel 3153 he takes hold of the pole at `$A2` or lower in the ninth run at the earliest. `grab_fair`: from below pixel 3152.7 (`placeR` < 807088), and in the
ninth run, he then has `$45` = 2, or `$45` = 1 with `$400` below `$B0` and `$700` below `$1C`, or `$400` below `$30` (`FairHold`), from the search in `Smb.Exec.PoleSoonNinth`.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Exec.PoleSoon (HS lo wide need drop inSet succ over inReach nearer startsNinth layersNinth lastOk nextOk fair unfair ninth_ok)
open Smb.Exec.PoleRight (cells keys)
open Smb.Exec.PoleBase (sv)
open Smb.Bound.Opening33 (X stopped readX)

/-! ## The layers -/

@[irreducible] def L9 : List ByteArray := layersNinth tt rk

structure Ninth : Prop where
  start : ∀ s ∈ startsNinth, drop nearer 9 s = true ∨ inSet rk (L9[9]!) s = true
  last : lastOk tt rk (L9[1]!) = true
  next : ∀ r, r < 8 → nextOk tt rk (r + 1) (L9[r + 2]!) (L9[r + 1]!) = true

theorem ninth : Ninth := by
  have k : (startsNinth.all (fun s => drop nearer 9 s || inSet rk (L9[9]!) s) && lastOk tt rk (L9[1]!) &&
      (List.range 8).all fun r => nextOk tt rk (r + 1) (L9[r + 2]!) (L9[r + 1]!)) = true := by unfold L9 tt rk; exact ninth_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

theorem set_mem {h : ByteArray} {s : HS} (i : inSet rk h s = true) : s.q ∈ Exec.PoleSoon.spots ∧ s.mode ∈ Exec.PoleSoon.optModes ∧ s.hit ∈ Exec.PoleSoon.hits := by
  unfold inSet at i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at i
  obtain ⟨⟨⟨a, b⟩, c⟩, _⟩ := i
  have w : (wide : Int) = 560 := rfl
  refine ⟨List.mem_map.2 ⟨(s.q - lo).toNat, List.mem_range.2 (by omega), by omega⟩, ?_, ?_⟩
  · cases s.mode with
    | none => decide
    | some m => cases m <;> decide
  · have : s.hit = 0 ∨ s.hit = 1 ∨ s.hit = 2 ∨ s.hit = 3 ∨ s.hit = 4 := by omega
    rcases this with e | e | e | e | e <;> rw [e] <;> decide

theorem last_facts {h : ByteArray} (ok : lastOk tt rk h = true) {s : HS} (i : inSet rk h s = true) (kx : s.x ∈ keys) (e : s.mode = some .s2) : unfair tt s = false := by
  obtain ⟨a, _, c⟩ := set_mem i
  obtain ⟨q, x, m, k⟩ := s
  simp only at a c kx e
  subst e
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok q a) x kx) k c
  rw [i] at this
  simpa using this

theorem next_facts {r : Nat} {h h' : ByteArray} (ok : nextOk tt rk r h h' = true) {s : HS} (i : inSet rk h s = true) (kx : s.x ∈ keys) :
    ∀ u ∈ succ tt s, drop nearer r u = true ∨ inSet rk h' u = true := by
  obtain ⟨a, b, c⟩ := set_mem i
  obtain ⟨q, x, m, k⟩ := s
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok q a) x kx) m b) k c
  simp only [i, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.or_eq_true] at this
  exact this

/-! ## To the paths -/

/-- **Behind `r` frames every low grab of the next movement is `fair`.** -/
def Fair : Nat → Spot → Prop
  | 0, s => ∀ y m b, Presses s.foot s.hit y m b → LowHold m b → fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa = true
  | r + 1, s => ∀ s', Goes s s' → Fair r s'

theorem Clear.fair {r : Nat} : ∀ {s : Spot}, Clear (r + 1) s → Fair r s := by
  induction r with
  | zero => intro s c y m b mv g; exact absurd g (c.1 y m b mv)
  | succ r ih => intro s c s' g; exact ih (c.2 s' g)

theorem Clear.less {s : Spot} {r : Nat} (c : Clear (r + 1) s) : Clear r s := by
  induction r generalizing s with
  | zero => trivial
  | succ r ih => exact ⟨c.1, fun s' g => ih (c.2 s' g)⟩
theorem Clear.mono {s : Spot} {r k : Nat} (h : r ≤ k) (c : Clear k s) : Clear r s := by
  induction h with
  | refl => exact c
  | step _ ih => exact ih c.less

/-- Too far away. -/
theorem nearer_clear {r : Nat} (hr : r ≤ 9) {s : Spot} (pl : Placed s.foot) (p : s.foot.p / 16 < nearer r) : Clear r s := by
  unfold nearer at p
  by_cases r8 : r < 8
  · rw [ite_eq_left r8] at p; exact (clear7 s pl p).mono (by omega)
  rw [ite_eq_right r8] at p
  have : r = 8 ∨ r = 9 := by omega
  rcases this with rfl | rfl
  · exact clear8 s pl (by omega)
  · exact back (by decide) (by decide) clear8 s pl (by omega)

theorem fair_last {s : Spot} {h : HS} (pl : Placed s.foot) (se : Sees s.foot s.hit h) (ok : h.mode = some .s2 → unfair tt h = false) {y : X} {m : Int} {b : AirS}
    (mv : Presses s.foot s.hit y m b) (g : LowHold m b) : fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa = true := by
  have e := (low_mode pl se mv g).1
  have u := ok e
  have t := over_at pl.sane pl.level se mv g.height.2
  have r := g.place
  obtain ⟨ran, em⟩ := Round.treads_ran pl.sane mv.treads
  have hq := se.q
  unfold over at t; rw [e] at t
  have q1 : h.q + sv (cells (ofX y)).v = m / 16 := by show h.q + sv y.v = _; omega
  have q2 : m / 16 / 16 = m / 256 := by omega
  cases f : fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa
  · refine absurd u (Bool.not_eq_false _ ▸ ?_)
    unfold unfair; rw [e]
    refine Bool.and_eq_true_iff.2 ⟨by decide, List.any_eq_true.2 ⟨_, t, ?_⟩⟩
    rw [q1, q2, r]
    show (true && !fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa) = true
    rw [f]; rfl
  · rfl

theorem run_fair : ∀ r : Nat, r ≤ 8 → ∀ s : Spot, ∀ h : HS, Placed s.foot → Sees s.foot s.hit h → h.q + 40 * r < 51100 →
    (drop nearer (r + 1) h = true ∨ inSet rk (L9[r + 1]!) h = true) → Fair r s := by
  intro r
  induction r with
  | zero =>
    intro _ s h pl se _ k
    by_cases far0 : h.q < nearer 1
    · exact (nearer_clear (by decide) pl (by rw [← se.q]; exact far0)).fair
    intro y m b mv g
    refine fair_last pl se (fun e => ?_) mv g
    rcases k with k | k
    · unfold drop at k
      simp only [Bool.or_eq_true, decide_eq_true_eq, far0, or_false] at k
      rw [e] at k; exact absurd k (by decide)
    · exact last_facts ninth.last k (by rw [se.x]; exact pl.sane.key) e
  | succ r ih =>
    intro hr s h pl se near k
    by_cases far0 : h.q < nearer (r + 2)
    · exact (nearer_clear (by omega) pl (by rw [← se.q]; exact far0)).fair
    have facts : ∀ u ∈ succ tt h, drop nearer (r + 1) u = true ∨ inSet rk (L9[r + 1]!) u = true := by
      rcases k with k | k
      · unfold drop at k
        simp only [Bool.or_eq_true, decide_eq_true_eq, far0, or_false] at k
        intro u hu
        have := need_next hu
        left; unfold drop; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
      · exact next_facts (ninth.next r (by omega)) k (by rw [se.x]; exact pl.sane.key)
    intro s' g
    have pl' := pl.next g
    have hq := se.q
    have gone (f : s'.foot.p / 16 < 50200) : Fair r s' := (nearer_clear (by omega) pl' (by unfold nearer; split <;> omega)).fair
    rcases sees_next pl.sane pl.level se (by omega) g with f | ⟨u, hu, se'⟩
    · exact gone f
    · rcases goes_far pl.sane g (by omega) with f | f
      · exact ih (by omega) s' u pl' se' (by rw [se'.q]; omega) (facts u hu)
      · exact gone f

/-- **From below pixel 3152.7 every low grab of the ninth movement is `fair`.** -/
theorem fair8 (s : Spot) (pl : Placed s.foot) (p : s.foot.p / 16 < 50443) : Fair 8 s := by
  by_cases f : s.foot.p / 16 < nearer 9
  · exact (nearer_clear (by decide) pl f).fair
  have e9 : nearer 9 = 50408 := by decide
  obtain ⟨t, is⟩ := pl.row
  let h : HS := ⟨s.foot.p / 16, cells (ofX s.foot.x), t, 4⟩
  refine run_fair 8 (Nat.le_refl 8) s h pl ⟨rfl, rfl, is, .inl rfl⟩ (by show s.foot.p / 16 + 40 * ((8 : Nat) : Int) < 51100; omega) (ninth.start h ?_)
  have w : (wide : Int) = 560 := rfl
  have lo' : lo = 50248 := rfl
  refine List.mem_flatMap.2 ⟨s.foot.p / 16, List.mem_filter.2 ⟨List.mem_map.2 ⟨(s.foot.p / 16 - lo).toNat, List.mem_range.2 (by omega), by omega⟩,
    by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩, List.mem_flatMap.2 ⟨t, ?_, ?_⟩⟩
  · cases t with
    | none => decide
    | some m => cases m <;> decide
  · rw [ite_eq_right (by cases t with
      | none => decide
      | some m => cases m <;> decide)]
    exact List.mem_map.2 ⟨_, pl.sane.key, rfl⟩

theorem Fair.path {n : Nat} {w : Nat → Spot} (c : Fair n (w 0)) (path : ∀ i, i < n → Goes (w i) (w (i + 1))) {y : X} {m : Int} {b : AirS}
    (mv : Presses (w n).foot (w n).hit y m b) (g : LowHold m b) : fair (m / 16) (stopped y y.v).md (cells (ofX y)).xa = true := by
  induction n generalizing w with
  | zero => exact c y m b mv g
  | succ n ih => exact ih (w := fun i => w (i + 1)) (c _ (path 0 (by omega))) (fun i hi => path (i + 1) (by omega)) mv

/-! ## On the RAM -/

/-- What the ninth run leaves of the grabs, at the collision (`$B15A`): `$45`, the fraction of his place, `$700`. -/
def FairHold (q : Ram) : Prop := q 0x45 = 2 ∨ (q 0x45 = 1 ∧ q 0x400 < 0xB0 ∧ q 0x700 < 0x1C) ∨ q 0x400 < 0x30

theorem rep_low (u : UInt8) : Exec.PoleRight.rep u < 0x1C ↔ u < 0x1C := by unfold Exec.PoleRight.rep; bv_decide

theorem fair_hold {q : Ram} (h : fair (placeR q / 16) (q 0x45) (Exec.PoleRight.rep (q 0x700)) = true) : FairHold q := by
  have f := (q 0x400).toNat_lt
  have e : placeR q / 16 % 16 = (q 0x400).toNat / 16 := by unfold placeR; omega
  unfold fair at h
  rw [e] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, rep_low] at h
  rcases h with (h | ⟨⟨h, k⟩, z⟩) | k
  · exact .inl h
  · exact .inr (.inl ⟨h, UInt8.lt_iff_toNat_lt.2 (by show _ < 176; omega), z⟩)
  · exact .inr (.inr (UInt8.lt_iff_toNat_lt.2 (by show _ < 48; omega)))

/-- The grab keeps the three cells, so it holds behind it too, where the pole has set him to pixel 3161. -/
theorem _root_.Smb.Level.Surface.Held.fair {s v : Plain} (d : Held s v) (h : FairHold s.ram) : FairHold v.ram := by
  unfold FairHold
  rw [d.kept 0x45 (by decide) (by decide), d.kept 0x400 (by decide) (by decide), d.kept 0x700 (by decide) (by decide)]; exact h

variable {w p : Nat → Ram} {q : Ram}

/-- **`Frame`s**: `w i` is the state at his routine in the run `i + 1`, `p i` the state at its collision, `q` that at the collision of the ninth. -/
theorem ram_fair (start : From (footOf (w 0))) (place : placeR (w 0) < 807088) (path : ∀ i, i < 8 → Frame (w i) (p i) (w (i + 1)))
    (M : Moves (w 8)) (a : AgreeM q (moveRam (w 8))) (t : Site q) (soft : Soft q) (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : FairHold q := by
  by_cases all : ∀ i, i < 8 → NearPole (p i)
  · obtain ⟨y, hx, mv⟩ := presses_at M a t.screen
    have go := frames_path start.inv fun i hi => ⟨path i hi, all i hi⟩
    have g := hold_low (w := fun i => spotOf (w i)) start go t mv h low
    have k := (fair8 (spotOf (w 0)) start.placed (by show placeR (w 0) / 16 < _; omega)).path (w := fun i => spotOf (w i)) go mv g
    refine fair_hold ?_
    rw [show q 0x45 = (stopped y y.v).md from congrArg X.md hx, show q 0x700 = y.xa from congrArg X.xa hx]; exact k
  -- he was left of pixel 3136: then he is too far away
  · obtain ⟨j, hj, far⟩ : ∃ i, i < 8 ∧ ¬ NearPole (p i) := by
      simpa only [Classical.not_forall, not_imp, exists_prop] using all
    exfalso
    have run (i k : Nat) (hk : i + k ≤ 8) : placeR (w (i + k)) ≤ placeR (w i) + 640 * k := by
      induction k with
      | zero => simp
      | succ k ih => have := ih (by omega); have := (path (i + k) (by omega)).gain; rw [← Nat.add_assoc]; push_cast; omega
    have e0 := run 0 j (by omega)
    rw [Nat.zero_add] at e0
    have e1 := place_step (path j hj).moves (path j hj).move
    have e2 := (path j hj).push
    have e3 := run (j + 1) (8 - (j + 1)) (by omega)
    rw [show j + 1 + (8 - (j + 1)) = 8 by omega] at e3
    have e4 := place_step M a
    have e5 := hold_px t soft h low
    unfold NearPole at far
    omega

/-- **From below pixel 3135.5 distance alone rules out a low grab in the ninth run.** -/
theorem ram_none (place : placeR (w 0) < 802688) (path : ∀ i, i < 8 → Frame (w i) (p i) (w (i + 1)))
    (M : Moves (w 8)) (a : AgreeM q (moveRam (w 8))) (t : Site q) (soft : Soft q) (h : Holds q) (low : 0xA2 ≤ sideInput q 0xCE) : False := by
  have run : ∀ k, k ≤ 8 → placeR (w k) ≤ placeR (w 0) + 640 * k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; have := ih (by omega); have := (path k (by omega)).gain; push_cast; omega
  have e3 := run 8 (Nat.le_refl 8)
  have e4 := place_step M a
  have e5 := hold_px t soft h low
  omega

/-- **The low grabs of the ninth run**, under the hypotheses of `grab_ninth`, from below pixel 3152.7; `From` is asked for from pixel 3135.5 on. -/
theorem grab_fair (place : placeR (w 0) < 807088) (at0 : w 0 0xB5 = 1 → placeR (w 0) < 802688 ∨ From (footOf (w 0)))
    (sink : ∀ i, i ≤ 8 → Sink (w i) (p i)) (keep : ∀ i, i < 8 → tall (w (i + 1)) ≤ tall (p i))
    (path : ∀ i, i < 8 → w i 0xB5 = 1 → p i 0xB5 = 1 → Frame (w i) (p i) (w (i + 1))) (M : w 8 0xB5 = 1 → Moves (w 8))
    (air : Falling.Airy (w 8)) (g : Grounded (w 8)) (t : Site (p 8)) (h : Holds (p 8)) (low : 0xA2 ≤ sideInput (p 8) 0xCE) : FairHold (p 8) := by
  have ce : 0xA0 ≤ p 8 0xCE := by
    rcases u8_split (p 8 0xCE) 0xA0 with k | k
    · have b : Above (p 8) := ⟨t.high, t.page, t.x1, t.x3, k, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
      exact (u8_absurd (by have := b.beside.y; bv_decide : sideInput (p 8) 0xCE < 0xA2) low).elim
    · exact k
  have s := on_screen (Nat.le_refl 8) sink keep t.screen (cat_a0 _ _ ce)
  have path' := fun i hi => path i hi (s i (by omega)).1 (s i (by omega)).2
  have M' := M (s 8 (Nat.le_refl 8)).1
  have a := (sink 8 (Nat.le_refl 8)).move
  have soft := soft_of M' a t.screen air g
  rcases at0 (s 0 (Nat.zero_le 8)).1 with f | f
  · exact (ram_none f path' M' a t soft h low).elim
  · exact ram_fair f place path' M' a t soft h low

#print axioms grab_fair
#print axioms Held.fair
end Smb.Level.Surface.Soon
