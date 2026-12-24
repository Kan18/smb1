import Smb.Level.Play.Lag

/-!
# Who has the screen far behind him comes late: one movement

`Lagging.go`: one movement of `Lag` keeps `Lagging`. `Lagging.late`: whoever is `D` pixels or more from the screen's edge at pixel `X` or further has made `N` movements, if `lateOk` says so for these numbers.
-/
namespace Smb.Level.Play.Lag

/-! ## The tables beyond their end -/

theorem worth_step (T : Array Int) (h : T = coldT ∨ T = hotT) (e : Int) : worth T e ≤ worth T (e + 1) := by
  by_cases a : 0 ≤ e
  · unfold worth; rw [if_pos a, if_pos (by omega)]; omega
  by_cases b : -40 ≤ e
  · have : ∀ n ∈ List.range 40, worth T (-1 - (n : Int)) ≤ worth T (-1 - (n : Int) + 1) := by rcases h with rfl | rfl <;> decide
    have k := this (-1 - e).toNat (List.mem_range.2 (by omega))
    rwa [show -1 - ((-1 - e).toNat : Int) = e by omega] at k
  · have far (e : Int) (l : e < -39) : worth T e = T.getD (T.size - 1) 0 := by
      have s : T.size ≤ 33 := by rcases h with rfl | rfl <;> decide
      unfold worth; rw [if_neg (by omega), Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [far e (by omega), far (e + 1) (by omega)]; exact Int.le_refl _
theorem worth_mono {T : Array Int} (h : T = coldT ∨ T = hotT) {e e' : Int} (l : e ≤ e') : worth T e ≤ worth T e' := by
  obtain ⟨n, rfl⟩ := Int.le.dest l
  induction n with
  | zero => simp
  | succ n ih => exact Int.le_trans (ih (by omega)) (by rw [show e + ((n + 1 : Nat) : Int) = e + (n : Int) + 1 by omega]; exact worth_step T h _)
theorem cold_hot (e : Int) : worth coldT e ≤ worth hotT e := by
  by_cases a : -40 ≤ e ∧ e < 0
  · have : ∀ n ∈ List.range 40, worth coldT (-1 - (n : Int)) ≤ worth hotT (-1 - (n : Int)) := by decide
    have k := this (-1 - e).toNat (List.mem_range.2 (by omega))
    rwa [show -1 - ((-1 - e).toNat : Int) = e by omega] at k
  · by_cases b : 0 ≤ e
    · unfold worth; rw [ite_eq_left b, ite_eq_left b]; exact Int.le_refl _
    · have far (T : Array Int) (s : T.size ≤ 33) : worth T e = T.getD (T.size - 1) 0 := by
        unfold worth; rw [ite_eq_right b, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [far _ (by decide), far _ (by decide)]; decide
theorem worth_top {T : Array Int} (h : T = coldT ∨ T = hotT) (e : Int) : worth T e ≤ 47168 := by
  have k := worth_mono h (show e ≤ max e 0 by omega)
  have : worth T (max e 0) ≤ 47168 := by unfold worth; rw [if_pos (by omega)]; omega
  omega

namespace Kind
variable (K : Kind)
theorem to_eq (n : Nat) : K.to_ n = worth coldT ∨ K.to_ n = worth hotT := by
  unfold to_
  split
  · exact .inr rfl
  · cases K <;> simp
theorem to_deep {n : Nat} (h : 14 ≤ n) : K.to_ n = worth hotT := by unfold to_; rw [if_pos h]
theorem to_mono {n : Nat} {e e' : Int} (l : e ≤ e') : K.to_ n e ≤ K.to_ n e' := by rcases K.to_eq n with h | h <;> rw [h] <;> exact worth_mono (by simp) l
theorem to_top {n : Nat} (e : Int) : K.to_ n e ≤ 47168 := by rcases K.to_eq n with h | h <;> rw [h] <;> exact worth_top (by simp) e
theorem small : 0 ≤ K.w ∧ K.w ≤ 456 ∧ 456 - K.w ≤ K.z ∧ K.z ≤ 6400 ∧ 0 ≤ K.v ∧ K.v ≤ 40 := by cases K <;> decide
theorem lift_low (j : Nat) : 456 - K.w ≤ K.lift j := by
  have s := K.small
  induction j with
  | zero => exact s.2.2.1
  | succ j ih => show _ ≤ up K.w (K.lift j); unfold up; split <;> omega
theorem lift_succ (j : Nat) : K.lift (j + 1) = up K.w (K.lift j) := rfl
theorem way_succ (j : Nat) : K.way (j + 1) = K.way j + 16 * min K.v (K.lift (j + 1) / 256) := rfl
theorem way_step (j : Nat) : K.way j ≤ K.way (j + 1) ∧ K.way (j + 1) ≤ K.way j + 640 := by
  have s := K.small; have l := K.lift_low (j + 1)
  rw [way_succ]; omega
theorem way_le (j : Nat) : 0 ≤ K.way j ∧ K.way j ≤ 640 * j := by
  induction j with
  | zero => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ j ih => have := K.way_step j; omega
theorem way_mono {i j : Nat} (h : i ≤ j) : K.way i ≤ K.way j := by
  induction h with
  | refl => exact Int.le_refl _
  | step _ ih => exact Int.le_trans ih (K.way_step _).1
theorem way_past {i j : Nat} (h : i ≤ j) : K.way j ≤ K.way i + 640 * ((j : Int) - i) := by
  induction h with
  | refl => omega
  | @step m _ ih => have := (K.way_step m).2; rw [Nat.succ_eq_add_one]; omega
theorem grow_mono (f j : Nat) : 0 ≤ K.grow f j ∧ K.grow f j ≤ K.grow f (j + 1) := by
  have a := K.way_mono (show min j (15 + f) ≤ min (j + 1) (15 + f) by omega)
  have b := (K.way_le (min j (15 + f))).1
  unfold grow; omega
theorem grow_wide {f f' : Nat} (h : f ≤ f') (j : Nat) : K.grow f j ≤ K.grow f' j := by
  have a := K.way_mono (show min j (15 + f) ≤ min j (15 + f') by omega)
  unfold grow; omega
theorem grow_last {f j : Nat} (hf : f ≤ 3) (h : last ≤ j) : K.grow f j = K.grow f last := by
  unfold grow last at *; rw [show min j (15 + f) = 15 + f by omega, show min 96 (15 + f) = 15 + f by omega]
theorem far_last {f : Nat} (hf : f ≤ 3) : K.grow f last ≤ (K.way last + 255) / 256 ∧ 116 ≤ (K.way last + 255) / 256 := by
  have b : ∀ K ∈ all, 116 ≤ (K.way last + 255) / 256 := by native_decide
  have b := b K K.mem_all
  have a := K.way_mono (show min last (15 + f) ≤ last by unfold last; omega)
  exact ⟨by unfold grow; omega, b⟩

end Kind

theorem mem_span {e : Int} (l : -116 ≤ e) (h : e ≤ 125) : e ∈ span := by
  unfold span
  exact List.mem_map.2 ⟨(e + 116).toNat, List.mem_range.2 (by omega), by omega⟩

namespace Kind
variable (K : Kind)
theorem way_low {j : Nat} (h : 1 ≤ j) : K.way j ≤ 640 * j - 256 := by
  have a : K.way 1 ≤ 384 := by cases K <;> decide
  have := K.way_past h; omega
theorem lift_z (j : Nat) : K.z ≤ K.lift j := by
  have s := K.small
  induction j with
  | zero => exact Int.le_refl _
  | succ j ih => rw [lift_succ]; unfold up; split <;> omega
theorem from_top {e : Int} (f : fits K e = true) (h : 123 ≤ e) : K.from_ e = 47168 := by
  have w (T : Array Int) : worth T e = 47168 := by unfold worth; rw [if_pos (by omega)]; omega
  cases K with
  | first | firstHot => simp [fits] at f; omega
  | cold | coldHot | hot => exact w _
end Kind

theorem reach_low {p g e : Int} (hp : 0 ≤ p) (hg : 0 ≤ g) (l : -116 ≤ e) : -116 ≤ reach p g e ∧ e ≤ reach p g e := by unfold reach; omega

/-- **The table**, for any number of movements and any excess. -/
theorem rows {K : Kind} {f' j : Nat} {e : Int} (hf : f' ≤ 3) (l : -116 ≤ e) (f : fits K e = true) :
    (K.lo ≤ j + 1 → K.way j + K.to_ (j + 1) (reach (K.way j) (K.grow f' j) e + 1) ≤ K.from_ e + 240 * f' + 640 * j + 384) ∧
      (1 ≤ j → K.lo ≤ j → K.way j + K.to_ j (reach (K.way j) (K.grow f' j) e) ≤ K.from_ e + 240 * f' + 640 * j ∧ (123 ≤ e + K.grow f' j → K.way j + 256 + K.to_ j 124 ≤ K.from_ e + 240 * f' + 640 * j)) := by
  by_cases big : 125 < e
  · have t := K.from_top f (by omega)
    have w := K.way_le j
    refine ⟨fun _ => ?_, fun h _ => ⟨?_, fun _ => ?_⟩⟩
    · have := K.to_top (n := j + 1) (reach (K.way j) (K.grow f' j) e + 1); omega
    · have := K.to_top (n := j) (reach (K.way j) (K.grow f' j) e); omega
    · have := K.to_top (n := j) 124; have := K.way_low h; omega
  have tab {n : Nat} (hn : n ≤ last) : (K.lo ≤ n + 1 → K.way n + K.to_ (n + 1) (reach (K.way n) (K.grow f' n) e + 1) ≤ K.from_ e + 240 * f' + 640 * n + 384) ∧
      (1 ≤ n → K.lo ≤ n → K.way n + K.to_ n (reach (K.way n) (K.grow f' n) e) ≤ K.from_ e + 240 * f' + 640 * n ∧ (123 ≤ e + K.grow f' n → K.way n + 256 + K.to_ n 124 ≤ K.from_ e + 240 * f' + 640 * n)) := by
    have k := table_ok
    simp only [tableOk, List.all_eq_true] at k
    have k := k f' (List.mem_range.2 (by omega)) K K.mem_all n (List.mem_range.2 (by omega))
    simp only [rowOk, List.all_eq_true] at k
    have k := k e (mem_span l (by omega))
    simp only [f, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, pushR, pushL, pushE] at k
    refine ⟨fun h => k.1.resolve_left (by omega), fun h h' => ?_⟩
    have k := k.2.resolve_left (by omega)
    exact ⟨k.1, fun h => k.2.resolve_left (by omega)⟩
  by_cases h : j ≤ last
  · exact tab h
  obtain ⟨a, b⟩ := tab (Nat.le_refl last)
  rw [K.to_deep (show 14 ≤ last + 1 by decide)] at a
  rw [K.to_deep (show 14 ≤ last by decide)] at b
  have e96 : last = 96 := rfl
  rw [K.to_deep (show 14 ≤ j + 1 by omega), K.to_deep (show 14 ≤ j by omega)]
  have lo : K.lo ≤ 16 := by cases K <;> decide
  have w := K.way_past (show last ≤ j by omega)
  have g := K.grow_last hf (show last ≤ j by omega)
  have fl := K.far_last hf
  have r : reach (K.way j) (K.grow f' j) e ≤ reach (K.way last) (K.grow f' last) e := by rw [g]; unfold reach; omega
  have t1 := worth_mono (T := hotT) (.inr rfl) (show reach (K.way j) (K.grow f' j) e + 1 ≤ reach (K.way last) (K.grow f' last) e + 1 by omega)
  have t0 := worth_mono (T := hotT) (.inr rfl) r
  have a := a (by omega)
  obtain ⟨b, c⟩ := b (by omega) (by omega)
  refine ⟨fun _ => by omega, fun _ _ => ⟨by omega, fun h => ?_⟩⟩
  have := c (by omega); omega

/-! ## What is carried -/

/-- The last push, or the start, `i` movements after the start; `f`: by how many movements more than 15 `$785` keeps the screen. `x0` may be taken a pixel too far at the screen's edge. -/
structure Held (C : Course) (K : Kind) (f i : Nat) (x0 l0 : Int) : Prop where
  base : x0 + K.from_ (x0 / 256 - l0 - 116) + 240 * f ≤ C.start + begin_ + 640 * i
  edge : 256 * l0 + 255 ≤ x0
  wall : x0 < 256 * (C.wall + 1) ∨ x0 / 256 = l0 ∨ K = .first ∨ K = .firstHot
  fit : fits K (x0 / 256 - l0 - 116) = true

/-- What it counts for the speed that his acceleration is doubled. -/
def Kind.debt (K : Kind) (n : Nat) : Int := (456 - K.w) * n

/-- The movements since then. -/
structure Runs (K : Kind) (f j : Nat) (x0 l0 : Int) (a : Spot) : Prop where
  place : a.x ≤ x0 + K.way j
  screen : l0 ≤ a.l
  rim : 256 * a.l + 255 ≤ x0 + K.way j
  dist : a.dist ≤ max 116 (x0 / 256 - l0 + K.grow f j)
  speed : max a.s 0 + K.debt a.owes ≤ K.lift j - K.short j
  timer : a.k ≤ 16 + f - j
  calm : K.calm = true → a.warm = false
  back : -a.s ≤ 456 * j
  quick : K ≠ .hot → a.quick = true → 14 ≤ j
  late : K.lo ≤ j

/-- **After at most `m` movements from the start.** -/
def Lagging (C : Course) (m : Nat) (a : Spot) : Prop := ∃ K f i j x0 l0, (f ≤ 3 ∧ f ≤ C.wait ∧ i + j ≤ m) ∧ Held C K f i x0 l0 ∧ Runs K f j x0 l0 a

theorem Lagging.mono {C : Course} {m n : Nat} {a : Spot} (h : Lagging C m a) (l : m ≤ n) : Lagging C n a := by
  obtain ⟨K, f, i, j, x0, l0, k, r⟩ := h; exact ⟨K, f, i, j, x0, l0, by omega, r⟩

/-- The same course, but `$785` keeps the screen for 15 movements only. -/
def Course.strict (C : Course) : Course := { C with wait := 0 }
theorem Held.course {C C' : Course} {K : Kind} {f i : Nat} {x0 l0 : Int} (h : Held C K f i x0 l0) (s : C'.start = C.start) (w : C'.wall = C.wall) : Held C' K f i x0 l0 :=
  ⟨by rw [s]; exact h.base, h.edge, by rw [w]; exact h.wall, h.fit⟩
theorem Lagging.wide {C : Course} {m : Nat} {a : Spot} (h : Lagging C.strict m a) : Lagging C m a := by
  obtain ⟨K, f, i, j, x0, l0, k, r, u⟩ := h; exact ⟨K, f, i, j, x0, l0, ⟨k.1, Nat.le_trans k.2.1 (Nat.zero_le _), k.2.2⟩, r.course rfl rfl, u⟩

/-- **The start**: he stands, at most 56 pixels from the screen's edge. -/
theorem Lagging.start {C : Course} {a : Spot} (x : a.x = C.start) (d : 0 ≤ a.dist ∧ a.dist ≤ 56) (e : 256 * a.l + 255 ≤ a.x) (s : a.s = 0) (k : a.k ≤ 16) (w : a.warm = false) (o : a.owes ≤ 1) (q : a.quick = false) : Lagging C 0 a := by
  unfold Spot.dist at d
  refine ⟨.first, 0, 0, 0, C.start, a.l, ⟨by decide, Nat.zero_le _, Nat.le_refl _⟩, ⟨?_, by omega, .inr (.inr (.inl rfl)), ?_⟩, ⟨?_, Int.le_refl _, ?_, ?_, ?_, k, fun _ => w, by omega, fun _ h => absurd (q.symm.trans h) (by decide), Nat.le_refl _⟩⟩
  · show C.start + begin_ + 240 * ((0 : Nat) : Int) ≤ _; omega
  · simp [fits]; omega
  · show _ ≤ C.start + 0; omega
  · show _ ≤ C.start + 0; omega
  · have : Kind.grow .first 0 0 = 0 := by decide
    rw [this]; unfold Spot.dist; omega
  · show max a.s 0 + (456 - 304) * (a.owes : Int) ≤ 152 - 112 * 0
    omega

/-! ## One movement -/

theorem heat_way (K : Kind) (j : Nat) : K.way j ≤ K.heated.way j := by
  induction j with
  | zero => cases K <;> exact Int.le_refl _
  | succ j ih =>
    have v : K.v ≤ K.heated.v := by cases K <;> decide
    have l : K.heated.lift (j + 1) = K.lift (j + 1) := by cases K <;> rfl
    rw [Kind.way_succ, Kind.way_succ, l]; omega
theorem heat_grow (K : Kind) (f j : Nat) : K.grow f j ≤ K.heated.grow f j := by
  have := heat_way K (min j (15 + f)); unfold Kind.grow; omega
theorem heat_from (K : Kind) : K.heated.from_ = K.from_ := by cases K <;> rfl
theorem heat_fits (K : Kind) (e : Int) : fits K.heated e = fits K e := by cases K <;> rfl

theorem Held.heat {C : Course} {K : Kind} {f i : Nat} {x0 l0 : Int} (h : Held C K f i x0 l0) : Held C K.heated f i x0 l0 :=
  ⟨by rw [heat_from]; exact h.base, h.edge, h.wall.imp id (·.imp id fun k => by rcases k with rfl | rfl <;> simp [Kind.heated]), by rw [heat_fits]; exact h.fit⟩

/-- The table is fast from `fast` on, not before; and it is well ahead of a stand after 16 movements. -/
theorem fast_of (K : Kind) {j : Nat} (h : 7168 ≤ K.lift j) : K.heated.fast ≤ j := by
  refine Nat.le_of_not_lt fun l => ?_
  have t : ∀ K ∈ Kind.all, ∀ j ∈ List.range K.heated.fast, K.lift j < 7168 := by native_decide
  have := t K K.mem_all j (List.mem_range.2 l); omega
theorem fast_up {K : Kind} (k : K = .firstHot ∨ K = .coldHot) {j : Nat} (h : K.fast ≤ j) : 7168 ≤ K.lift j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  have w : K.w = 304 := by rcases k with rfl | rfl <;> rfl
  induction n with
  | zero => rcases k with rfl | rfl <;> native_decide
  | succ n ih => have := ih (by omega); rw [← Nat.add_assoc, Kind.lift_succ, w]; unfold up; split <;> omega
theorem deep (K : Kind) {j : Nat} (h : 15 ≤ j) : 863 ≤ K.lift j - K.short j := by
  have t : ∀ K ∈ Kind.all, ∀ j ∈ (List.range 24), 15 ≤ j → 863 ≤ K.lift j - K.short j := by native_decide
  by_cases l : j < 24
  · exact t K K.mem_all j (List.mem_range.2 l) h
  · have up : ∀ n, 863 ≤ K.lift (24 + n) := by
      intro n
      have s := K.small
      induction n with
      | zero => have := t; revert K; intro K; cases K <;> native_decide
      | succ n ih => rw [← Nat.add_assoc, Kind.lift_succ]; unfold Lag.up; split <;> omega
    have := up (j - 24)
    rw [show 24 + (j - 24) = j by omega] at this
    have z : K.short j = 0 := by
      have : K.fast ≤ 23 := by cases K <;> decide
      unfold Kind.short; rw [show K.fast - j = 0 by omega]; rfl
    omega
/-- Speed 25 takes 14 movements. -/
theorem long (K : Kind) (n : K ≠ .hot) {j : Nat} (h : 6400 ≤ K.lift j) : 14 ≤ j := by
  refine Nat.le_of_not_lt fun l => ?_
  have t : ∀ K ∈ ([.first, .firstHot, .cold, .coldHot] : List Kind), ∀ j ∈ List.range 14, K.lift j < 6400 := by native_decide
  have := t K (by cases K <;> simp_all) j (List.mem_range.2 l); omega

variable {C : Course} {K : Kind} {f i j : Nat} {x0 l0 t : Int} {a b c : Spot}

theorem debt_cold (h : K.w = 304) (n : Nat) : K.debt n = 152 * n := by unfold Kind.debt; rw [h]; rfl
theorem debt_hot (n : Nat) : Kind.debt .hot n = 40 * n := rfl

/-- The speed behind a movement, before the screen's edge may stop him. -/
theorem speed_go (r : Runs K f j x0 l0 a) (g : Go a c t) : max t 0 + K.debt c.owes ≤ K.lift (j + 1) - K.short (j + 1) := by
  have s := K.small
  have z := K.lift_z j
  have sp := r.speed
  have cases_ : K.calm = true ∧ K.w = 304 ∧ 152 ≤ K.z ∧ K.short j = 0 ∧ K.short (j + 1) = 0 ∨ K = .hot ∨ (K = .firstHot ∨ K = .coldHot) ∧ 16 ≤ j ∧ K.w = 304 ∧ K.short j = 112 * ((K.fast - j : Nat) : Int) ∧ K.short (j + 1) = 112 * ((K.fast - (j + 1) : Nat) : Int) := by
    cases K with
    | first => exact .inl ⟨rfl, rfl, by decide, by simp [Kind.short, Kind.fast], by simp [Kind.short, Kind.fast]⟩
    | cold => exact .inl ⟨rfl, rfl, by decide, by simp [Kind.short, Kind.fast], by simp [Kind.short, Kind.fast]⟩
    | hot => exact .inr (.inl rfl)
    | firstHot => exact .inr (.inr ⟨.inl rfl, r.late, rfl, rfl, rfl⟩)
    | coldHot => exact .inr (.inr ⟨.inr rfl, r.late, rfl, rfl, rfl⟩)
  have top := g.top; have ow := g.owes; have back := r.back
  -- just stopped, with `$700` still high
  by_cases qk : a.quick = true
  · have ru := g.rush qk
    by_cases hh : K = .hot
    · subst hh
      rw [debt_hot, Kind.lift_succ, show Kind.short .hot (j + 1) = 0 by simp [Kind.short, Kind.fast]]
      simp only [Kind.z] at z
      unfold up; simp only [Kind.w]; split <;> omega
    · have := deep K (show 15 ≤ j + 1 by have := r.quick hh qk; omega)
      rw [debt_cold (by cases K <;> simp_all [Kind.w])]; omega
  have qk : a.quick = false := by simpa using qk
  have fast := g.fast qk; have slow := g.slow qk
  rcases cases_ with ⟨cm, w, z1, s0, s1⟩ | rfl | ⟨kk, h16, w, s0, s1⟩
  · rw [r.calm cm] at slow
    rw [s0, debt_cold w] at sp; rw [s1, debt_cold w, Kind.lift_succ]
    have l1 : a.s < 0 → 456 ≤ K.lift j := by
      intro h
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      have := K.lift_z n
      rw [Nat.add_comm, Kind.lift_succ, w]; unfold up; split <;> omega
    simp only [Bool.false_eq_true, ite_false] at slow
    unfold up; rw [w]
    by_cases hs : a.s < 6400
    · rcases slow hs with ⟨n, k⟩ | ⟨k, _⟩
      · have := l1 n; split <;> omega
      · split <;> omega
    · split <;> omega
  · have s0 : Kind.short .hot j = 0 := by simp [Kind.short, Kind.fast]
    have s1 : Kind.short .hot (j + 1) = 0 := by simp [Kind.short, Kind.fast]
    rw [s0, debt_hot] at sp; rw [s1, debt_hot, Kind.lift_succ]
    unfold up
    simp only [Kind.w, Kind.z] at z s ⊢
    by_cases hs : a.s < 6400
    · rcases slow hs with ⟨n, k⟩ | ⟨_, k⟩ <;> split <;> omega
    · split <;> omega
  · have dp := deep K (show 15 ≤ j + 1 by omega)
    rw [s0, debt_cold w] at sp
    rw [debt_cold w]
    have slow : a.s < 6400 → a.s < 0 ∧ t ≤ 455 ∧ c.owes ≤ 1 ∨ t + 152 * c.owes ≤ max a.s 0 + 152 * a.owes + 416 := fun h => (slow h).imp id fun k => by
      have := k.1; split at this <;> omega
    have hh : K.heated = K := by rcases kk with rfl | rfl <;> rfl
    have f1 : K.fast ≤ j ∧ 7168 ≤ K.lift j ∧ K.fast - j = 0 ∧ K.fast - (j + 1) = 0 ∨ K.fast - j = (K.fast - (j + 1)) + 1 ∧ (K.fast - (j + 1) = 0 ∨ up K.w (K.lift j) < 7168) := by
      by_cases q : K.fast ≤ j
      · exact .inl ⟨q, fast_up kk q, by omega, by omega⟩
      · refine .inr ⟨by omega, ?_⟩
        by_cases q' : K.fast ≤ j + 1
        · exact .inl (by omega)
        · refine .inr (Int.lt_of_not_ge fun h => q' ?_)
          have := fast_of K (j := j + 1) h
          rwa [hh] at this
    rw [s1] at dp ⊢
    rw [Kind.lift_succ] at dp ⊢
    generalize K.fast - j = f0 at *
    generalize K.fast - (j + 1) = f2 at *
    rw [w] at dp f1 ⊢
    unfold up at dp f1 ⊢
    by_cases hs : a.s < 6400
    · rcases slow hs with n | k
      · omega
      · rcases f1 with f1 | f1 <;> split at dp <;> simp_all <;> omega
    · rcases f1 with f1 | f1 <;> split at dp <;> simp_all <;> omega

/-- **His routine, for the kind `K'` with the same table of speeds.** -/
theorem runs_go (r : Runs K f j x0 l0 a) (g : Go a c t) (e : 256 * l0 + 255 ≤ x0) {K' : Kind} (wy : ∀ n, K.way n ≤ K'.way n) (gr : ∀ n, K.grow f n ≤ K'.grow f n) (li : ∀ n, K'.lift n = K.lift n) (bo : ∀ n, K'.debt n = K.debt n)
    (v : t / 256 ≤ K'.v) (sp : max t 0 + K.debt c.owes ≤ K.lift (j + 1) - K'.short (j + 1)) (sp0 : 407 ≤ K.lift (j + 1) - K'.short (j + 1))
    (cm : K'.calm = true → c.warm = false) (hh : K' ≠ .hot → K ≠ .hot) (lt : K'.lo ≤ j + 1) : Runs K' f (j + 1) x0 l0 c := by
  have w' := wy j
  have s' := K'.way_step j
  have s := K'.small
  have ws := K'.way_succ j
  have lz := K'.lift_z (j + 1)
  have tl : t ≤ K'.lift (j + 1) := by
    have b0 : 0 ≤ K.debt c.owes := by have := K.small; unfold Kind.debt; exact Int.mul_nonneg (by omega) (by omega)
    have k0 : 0 ≤ K'.short (j + 1) := by unfold Kind.short; omega
    rw [li]; omega
  have px : c.x ≤ x0 + K'.way (j + 1) ∨ c.x ≤ 256 * c.l + 255 := g.place.imp (fun h => by have := r.place; omega) id
  have rim : 256 * c.l + 255 ≤ x0 + K'.way (j + 1) := by
    rcases g.moves with m | m
    · have := r.rim; omega
    · unfold Spot.dist at m; omega
  have x : c.x ≤ x0 + K'.way (j + 1) := px.elim id fun h => by omega
  refine ⟨x, Int.le_trans r.screen g.screen, rim, ?_, ?_, by have := g.timer; have := r.timer; omega, cm, ?_, fun n q => ?_, lt⟩
  · have gs := K'.grow_mono f j
    have d := r.dist
    have gj := gr j
    by_cases k : 2 ≤ a.k
    · have := g.kept k
      have rk := r.timer
      have e15 : min (j + 1) (15 + f) = j + 1 := by omega
      have : K'.grow f (j + 1) = (K'.way (j + 1) + 255) / 256 := by unfold Kind.grow; rw [e15]
      have := r.screen
      rw [‹K'.grow f (j + 1) = _›]; unfold Spot.dist; omega
    · have := g.follow (by omega); omega
  · rw [bo, li]; rcases g.speed with h | ⟨h, h', o⟩
    · rw [h]; exact sp
    · have : K.debt c.owes ≤ 152 := by
        have k : K.debt c.owes ≤ K.debt 1 := by
          have := K.small; unfold Kind.debt; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        exact Int.le_trans k (by cases K <;> decide)
      omega
  · have := r.back; have := g.down
    rcases g.speed with h | h <;> omega
  · rcases g.quick q with q | q | q
    · have := r.quick (hh n) q; omega
    · exact long K' n (by omega)
    · have := r.back; have := g.down; omega

/-- **His routine**: the kind may get hot. The state before it fits that kind too, but for its least number of movements. -/
theorem go_kind (r : Runs K f j x0 l0 a) (h : Held C K f i x0 l0) (g : Go a c t) : ∃ K', Held C K' f i x0 l0 ∧ Runs K' f (j + 1) x0 l0 c ∧ a.x ≤ x0 + K'.way j ∧ 256 * a.l + 255 ≤ x0 + K'.way j ∧
    a.dist ≤ max 116 (x0 / 256 - l0 + K'.grow f j) ∧ (K'.calm = true → c.warm = false) := by
  have sg := speed_go r g
  have lz := K.lift_z j
  have l1 : 407 ≤ K.lift (j + 1) := by have := K.small; rw [Kind.lift_succ]; unfold up; cases K <;> simp only [Kind.w, Kind.z] at * <;> split <;> omega
  have top := g.top
  by_cases hot : K.calm = false
  · have v : K.v = 40 := by cases K <;> simp_all [Kind.calm, Kind.v]
    have short : 407 ≤ K.lift (j + 1) - K.short (j + 1) := by
      by_cases z : K = .hot
      · subst z; simp only [Kind.short, Kind.fast]; omega
      · have : 16 ≤ j := by have := r.late; cases K <;> simp_all [Kind.calm, Kind.lo]
        have := deep K (show 15 ≤ j + 1 by omega); omega
    exact ⟨K, h, runs_go r g h.edge (fun _ => Int.le_refl _) (fun _ => Int.le_refl _) (fun _ => rfl) (fun _ => rfl) (by omega) sg (by omega) (fun k => by rw [hot] at k; cases k) id (by have := r.late; omega),
      r.place, r.rim, r.dist, fun k => by rw [hot] at k; cases k⟩
  have hot : K.calm = true := by simpa using hot
  have z1 : K.short (j + 1) = 0 := by cases K <;> simp_all [Kind.calm, Kind.short, Kind.fast]
  rw [z1] at sg
  cases w : c.warm with
  | false =>
    have v : K.v = 27 := by cases K <;> simp_all [Kind.calm, Kind.v]
    have := g.cool w
    exact ⟨K, h, runs_go r g h.edge (fun _ => Int.le_refl _) (fun _ => Int.le_refl _) (fun _ => rfl) (fun _ => rfl) (by omega) (by omega) (by omega) (fun _ => w) id (by have := r.late; omega),
      r.place, r.rim, r.dist, fun _ => w.symm ▸ rfl⟩
  | true =>
    have v : K.heated.v = 40 := by cases K <;> simp_all [Kind.calm, Kind.v, Kind.heated]
    have cl : K.heated.calm = false := by cases K <;> simp_all [Kind.calm, Kind.heated]
    have li : ∀ n, K.heated.lift n = K.lift n := fun n => by cases K <;> rfl
    have heat := (g.heat w).resolve_left (by rw [r.calm hot]; simp)
    have b0 : 0 ≤ K.debt c.owes := by have := K.small; unfold Kind.debt; exact Int.mul_nonneg (by omega) (by omega)
    have key : 16 ≤ j + 1 ∧ (7168 ≤ t → K.heated.short (j + 1) = 0) := by
      have f : 7168 ≤ t → K.heated.fast ≤ j + 1 := fun k => fast_of K (by omega)
      have lo : 22 ≤ K.heated.fast := by cases K <;> simp_all [Kind.calm, Kind.heated, Kind.fast]
      refine ⟨?_, fun k => by unfold Kind.short; rw [show K.heated.fast - (j + 1) = 0 by have := f k; omega]; rfl⟩
      rcases heat with k | k
      · have := f k; omega
      · have := r.back; have := g.down; omega
    have dp := deep K.heated (show 15 ≤ j + 1 by omega)
    rw [li] at dp
    have lo : K.heated.lo ≤ j + 1 := by have : K.heated.lo ≤ 16 := by cases K <;> decide
                                        omega
    refine ⟨K.heated, h.heat, runs_go r g h.edge (heat_way K) (heat_grow K f) li (fun s => by cases K <;> rfl) (by omega) ?_ (by omega) (fun k => by rw [cl] at k; cases k) (fun _ => by rintro rfl; cases hot) lo, ?_, ?_, ?_, fun k => by rw [cl] at k; cases k⟩
    · rcases heat with k | k
      · rw [key.2 k]; omega
      · have : K.debt c.owes ≤ 304 := by
          have o := g.owes.1
          have k : K.debt c.owes ≤ K.debt 2 := by
            have := K.small; unfold Kind.debt; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          exact Int.le_trans k (by cases K <;> decide)
        omega
    · have := heat_way K j; have := r.place; omega
    · have := heat_way K j; have := r.rim; omega
    · have := heat_grow K f j; have := r.dist; omega

theorem next_from {n : Nat} {q : Bool} (h : q = true → 14 ≤ n) (e : Int) : (K.next q).from_ e ≤ K.to_ n e := by
  cases q with
  | true => rw [K.to_deep (h rfl)]; exact Int.le_refl _
  | false =>
    unfold Kind.to_
    split
    · cases K <;> first | exact cold_hot e | exact Int.le_refl _
    · cases K <;> exact Int.le_refl _

/-- **A push starts the count again**, if the value of the place and distance behind it is right. -/
theorem fresh {W : Int} (cw : K.calm = true → c.warm = false) (hW : W = C.wall) (p : Push W c b) {n o : Nat} {x1 : Int} (hq : K ≠ .hot → b.quick = true → 14 ≤ o) (hx : x1 = max b.x (256 * b.l + 255))
    (k : x1 + K.to_ o (x1 / 256 - b.l - 116) ≤ C.start + begin_ + 640 * (n : Int)) (ho : K = .hot → 1 ≤ o) : Lagging C.strict n b := by
  subst hW
  have w0 : (K.next b.quick).way 0 = 0 := rfl
  have g0 := ((K.next b.quick).grow_mono 0 0).1
  have ps := p.speed; have pw := p.wall; have po := p.owes
  have fr : (K.next b.quick).from_ (x1 / 256 - b.l - 116) ≤ K.to_ o (x1 / 256 - b.l - 116) := by
    by_cases h : K = .hot
    · subst h
      have : Kind.to_ .hot o = worth hotT := by unfold Kind.to_; split <;> rfl
      rw [this]; cases b.quick <;> exact Int.le_refl _
    · exact next_from (hq h) _
  have sort : K.next b.quick = .hot ∨ K.next b.quick = .cold ∧ K.calm = true ∧ b.quick = false := by cases K <;> cases b.quick <;> simp [Kind.next, Kind.calm]
  have es : C.strict.start = C.start ∧ C.strict.wall = C.wall := ⟨rfl, rfl⟩
  refine ⟨K.next b.quick, 0, n, 0, x1, b.l, ⟨by decide, Nat.zero_le _, Nat.le_refl _⟩, ⟨by rw [es.1]; omega, by omega, ?_, by rcases sort with h | ⟨h, _⟩ <;> rw [h] <;> simp [fits]⟩,
    ⟨by omega, Int.le_refl _, by omega, by unfold Spot.dist; omega, ?_, p.timer, ?_, by omega, ?_, by rcases sort with h | ⟨h, _⟩ <;> rw [h] <;> exact Nat.le_refl _⟩⟩
  · by_cases q : b.x < 256 * b.l + 255
    · exact .inr (.inl (by omega))
    · exact .inl (by rw [es.2]; omega)
  · rcases sort with h | ⟨h, cm, _⟩ <;> rw [h]
    · show max b.s 0 + 40 * (b.owes : Int) ≤ 335 - 112 * 0
      omega
    · have := p.fine (p.warm.trans (cw cm))
      show max b.s 0 + 152 * (b.owes : Int) ≤ 456 - 112 * 0
      omega
  · intro q
    rcases sort with h | ⟨_, cm, _⟩
    · rw [h] at q; cases q
    · exact p.warm.trans (cw cm)
  · intro q q'
    rcases sort with h | ⟨_, _, h⟩
    · exact absurd h q
    · rw [h] at q'; cases q'

theorem excess {x x0 l l0 p g : Int} (hx : x ≤ x0 + p) (hl : l0 ≤ l) (d : x / 256 - l ≤ max 116 (x0 / 256 - l0 + g)) : x / 256 - l - 116 ≤ reach p g (x0 / 256 - l0 - 116) := by
  unfold reach; omega

/-- The place and the excess behind a push to the right, if he has not got any further before it. -/
theorem right_of {x y l p g x0 l0 : Int} (hp : 0 ≤ p) (hg : 0 ≤ g) (e0 : l0 ≤ x0 / 256) (hy : y = x + 256) (hl : l0 ≤ l) (rim : 256 * l + 255 ≤ x0 + p) (h : x ≤ x0 + p ∧ x / 256 - l ≤ max 116 (x0 / 256 - l0 + g) ∨ x ≤ 256 * l + 255) :
    max y (256 * l + 255) ≤ x0 + p + 256 ∧ max y (256 * l + 255) / 256 - l - 116 ≤ reach p g (x0 / 256 - l0 - 116) + 1 := by
  have lo := (reach_low hp hg (show -116 ≤ x0 / 256 - l0 - 116 by omega)).1
  subst hy
  rcases h with ⟨a, b⟩ | a
  · have e := excess a hl b
    exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
/-- Behind a push to the left. -/
theorem left_of {x y l p g x0 l0 : Int} (hp : 0 ≤ p) (hg : 0 ≤ g) (e0 : l0 ≤ x0 / 256) (hy : y = x - 256) (hl : l0 ≤ l) (rim : 256 * l + 255 ≤ x0 + p) (a : x ≤ x0 + p) (b : x / 256 - l ≤ max 116 (x0 / 256 - l0 + g)) :
    max y (256 * l + 255) ≤ x0 + p ∧ max y (256 * l + 255) / 256 - l - 116 ≤ reach p g (x0 / 256 - l0 - 116) := by
  have lo := (reach_low hp hg (show -116 ≤ x0 / 256 - l0 - 116 by omega)).1
  subst hy
  have e := excess a hl b
  exact ⟨by omega, by omega⟩

/-- He stops or goes back: he is no further from the edge than before, and the screen has not moved unless he is far from it. -/
theorem back_of (g : Go a c t) (px : a.x ≤ x0 + K.way j) (pr : 256 * a.l + 255 ≤ x0 + K.way j) (pd : a.dist ≤ max 116 (x0 / 256 - l0 + K.grow f j)) (q : c.x ≤ a.x ∨ c.x ≤ 256 * c.l + 255) :
    256 * c.l + 255 ≤ x0 + K.way j ∧ (c.x ≤ x0 + K.way j ∧ c.x / 256 - c.l ≤ max 116 (x0 / 256 - l0 + K.grow f j) ∨ c.x ≤ 256 * c.l + 255) := by
  have gm := g.moves
  unfold Spot.dist at gm pd
  refine ⟨by omega, ?_⟩
  rcases q with q | q
  · refine .inl ⟨by omega, ?_⟩
    by_cases k : 2 ≤ a.k
    · have := g.kept k; omega
    · have := g.follow (by omega); unfold Spot.dist at this; omega
  · exact .inr q

/-- **A push** after a movement of the kind `K`. -/
theorem push_held (h : Held C K f i x0 l0) (hf : f ≤ 3) (rc : Runs K f (j + 1) x0 l0 c) (px : a.x ≤ x0 + K.way j) (pr : 256 * a.l + 255 ≤ x0 + K.way j) (pd : a.dist ≤ max 116 (x0 / 256 - l0 + K.grow f j))
    (cw : K.calm = true → c.warm = false) (g : Go a c t) (p : Push C.wall c b) : Lagging C.strict (i + j + 1) b := by
  have e1 : l0 ≤ x0 / 256 := by have := h.edge; omega
  have e0 : -116 ≤ x0 / 256 - l0 - 116 := by omega
  have R := (rows (j := j) hf e0 h.fit).1 rc.late
  obtain ⟨L, E⟩ := (rows (j := j + 1) hf e0 h.fit).2 (by omega) rc.late
  have base := h.base
  have d := rc.dist
  unfold Spot.dist at d
  have hq : K ≠ .hot → b.quick = true → 14 ≤ j + 1 := fun n q => by
    have rs := rc.speed; have rb := rc.back
    have b0 : 0 ≤ K.debt c.owes := by have := K.small; unfold Kind.debt; exact Int.mul_nonneg (by omega) (by omega)
    have k0 : 0 ≤ K.short (j + 1) := by unfold Kind.short; omega
    rcases p.quick q with q | q | q
    · exact rc.quick n q
    · exact long K n (by omega)
    · omega
  refine fresh cw rfl p hq rfl ?_ fun _ => by omega
  rw [p.screen]
  rcases p.way with ⟨s, x⟩ | x
  · have back : (c.x ≤ a.x ∨ c.x ≤ 256 * c.l + 255) → max b.x (256 * c.l + 255) + K.to_ (j + 1) (max b.x (256 * c.l + 255) / 256 - c.l - 116) ≤ C.start + begin_ + 640 * ((i + j + 1 : Nat) : Int) := fun q => by
      obtain ⟨m, n⟩ := back_of g px pr pd q
      obtain ⟨u, v⟩ := right_of (K.way_le j).1 (K.grow_mono f j).1 e1 x rc.screen m n
      have := K.to_mono (n := j + 1) v
      omega
    rcases g.stop s with q | q | q
    · exact back (.inl q)
    · exact back (.inr q)
    · have xc := rc.place
      unfold Spot.dist at q
      have E := E (by omega)
      have : max b.x (256 * c.l + 255) = c.x + 256 ∧ max b.x (256 * c.l + 255) / 256 - c.l - 116 = 124 := by rw [x]; omega
      rw [this.2, this.1]; omega
  · obtain ⟨u, v⟩ := left_of (K.way_le (j + 1)).1 (K.grow_mono f (j + 1)).1 e1 x rc.screen rc.rim rc.place d
    have := K.to_mono (n := j + 1) v
    omega

/-- **One movement**: his routine, and a push or none. -/
theorem Lagging.go {m : Nat} (h : Lagging C m a) (g : Go a c t) (p : b = c ∨ Push C.wall c b) : Lagging C (m + 1) b := by
  obtain ⟨K, f, i, j, x0, l0, le, h, r⟩ := h
  obtain ⟨K', h', r', px, pr, pd, cw⟩ := go_kind r h g
  rcases p with rfl | p
  · exact ⟨K', f, i, j + 1, x0, l0, by omega, h', r'⟩
  · exact ((push_held h' le.1 r' px pr pd cw g p).mono (by omega)).wide
/-- **Behind a push** `$785` is new, so what it has kept the screen longer is gone. -/
theorem Lagging.pushed {m : Nat} (h : Lagging C m a) (g : Go a c t) (p : Push C.wall c b) : Lagging C.strict (m + 1) b := by
  obtain ⟨K, f, i, j, x0, l0, le, h, r⟩ := h
  obtain ⟨K', h', r', px, pr, pd, cw⟩ := go_kind r h g
  exact (push_held h' le.1 r' px pr pd cw g p).mono (by omega)
/-- **`$785` will stand still for 3 movements**: that costs 2. -/
theorem Lagging.bump {m k : Nat} (h : Lagging C.strict m a) (k1 : 1 ≤ a.k) (hk : k ≤ a.k + 3) (hw : 3 ≤ C.wait) : Lagging C (m + 2) { a with k := k } := by
  obtain ⟨K, f, i, j, x0, l0, ⟨f3, f0, le⟩, h, r⟩ := h
  obtain rfl : f = 0 := Nat.le_zero.1 f0
  have base := h.base; have tm := r.timer; have g := K.grow_wide (Nat.zero_le 3) j; have d := r.dist
  have es : C.strict.start = C.start ∧ C.strict.wall = C.wall := ⟨rfl, rfl⟩
  rw [es.1] at base
  exact ⟨K, 3, i + 2, j, x0, l0, ⟨Nat.le_refl _, hw, by omega⟩, ⟨by omega, h.edge, h.wall, h.fit⟩, ⟨r.place, r.screen, r.rim, by show a.dist ≤ _; omega, r.speed, by show k ≤ _; omega, r.calm, r.back, r.quick, r.late⟩⟩

/-! ## The result -/

/-- With these numbers fewer than `N` movements are not enough for a distance `D` at pixel `X`. -/
def lateRow (C : Course) (X D : Int) (N : Nat) (K : Kind) (f j : Nat) : Bool := decide (K.way j ≤ 256 * (X - C.wall - 1)) ||
  decide (C.start + begin_ + 640 * ((N : Int) - 1) < 256 * X - K.way j + worth coldT (D - 116 - K.grow f j) + 240 * f + 640 * j)
def lateOk (C : Course) (X D : Int) (N : Nat) : Bool := decide (182 ≤ D ∧ D ≤ 239) && decide (C.wall < X) &&
  ([.cold, .coldHot, .hot] : List Kind).all fun K => decide (256 * (X - C.wall - 1) < K.way last) && (List.range (min 3 C.wait + 1)).all fun f => (List.range (last + 1)).all fun j => lateRow C X D N K f j

theorem grow_top (K : Kind) {f : Nat} (hf : f ≤ 3) (j : Nat) : K.grow f j ≤ 24 := by
  have t : ∀ K ∈ Kind.all, ∀ j ∈ List.range 19, (K.way j + 255) / 256 ≤ 24 := by native_decide
  exact t K K.mem_all (min j (15 + f)) (List.mem_range.2 (by omega))

/-- **Whoever is far from the screen's edge comes late.** -/
theorem Lagging.late {X D : Int} {N m : Nat} (ok : lateOk C X D N = true) (h : Lagging C m a) (d : D ≤ a.dist) (x : 256 * X ≤ a.x) : N ≤ m := by
  obtain ⟨K, f, i, j, x0, l0, ⟨hf, hw, le⟩, h, r⟩ := h
  simp only [lateOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨D1, D2⟩, W⟩, T⟩ := ok
  have gt := grow_top K hf j
  have dist := r.dist
  have far : 57 < x0 / 256 - l0 := by omega
  have nf : K ≠ .first ∧ K ≠ .firstHot := by constructor <;> (rintro rfl; have := h.fit; simp [fits] at this; omega)
  have wall : x0 < 256 * (C.wall + 1) := by
    rcases h.wall with k | k | k | k
    · exact k
    · omega
    · exact absurd k nf.1
    · exact absurd k nf.2
  have mem : K ∈ ([.cold, .coldHot, .hot] : List Kind) := by cases K <;> simp_all
  have base := h.base
  have worth_ : worth coldT (D - 116 - K.grow f j) ≤ K.from_ (x0 / 256 - l0 - 116) := by
    have pos (T : Array Int) (e : Int) (h : 0 ≤ e) : worth T e = min (384 * e) 47168 := by unfold worth; rw [if_pos h]
    have : K.from_ (x0 / 256 - l0 - 116) = min (384 * (x0 / 256 - l0 - 116)) 47168 := by
      cases K with
      | first => exact absurd rfl nf.1
      | firstHot => exact absurd rfl nf.2
      | cold | coldHot | hot => exact pos _ _ (by omega)
    rw [this, pos _ _ (by omega)]; omega
  have T := List.all_eq_true.1 T K mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at T
  have rowOf {n : Nat} (hn : n ≤ last) := List.all_eq_true.1 (List.all_eq_true.1 T.2 f (List.mem_range.2 (by omega))) n (List.mem_range.2 (by omega))
  simp only [lateRow, Bool.or_eq_true, decide_eq_true_eq] at rowOf
  have px := r.place
  by_cases b : j ≤ last
  · have := rowOf b; omega
  · have w := K.way_past (show last ≤ j by omega)
    have g := K.grow_last hf (show last ≤ j by omega)
    have k := rowOf (Nat.le_refl last)
    have q := T.1
    rw [g] at worth_
    omega

#print axioms Lagging.go
#print axioms Lagging.late
end Smb.Level.Play.Lag
