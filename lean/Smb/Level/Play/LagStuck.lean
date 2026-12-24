import Smb.Level.Play.LagStep

/-!
# Who has the screen far behind him comes late: a stop, and a wall close to the goal

* `Halt`: the collision may stop him without a push. `Lagging.halt`: that costs him only.
* `Lagging` allows pushes only up to `Course.wall`. A wall close to the goal (at the flagpole its own block) is counted here in a plain way: from the first push there on (`Stuck`) no movement takes him further than a
  pixel, as he has been stopped, for 16 movements. `Slow` is `Lagging` or that. `Slow.tick`: one movement, then nothing, a stop or a push. `Slow.late`: the result.
-/
namespace Smb.Level.Play.Lag
variable {C : Course} {K : Kind} {i j m : Nat} {x0 l0 t P : Int} {a b c : Spot}

/-- **He is stopped**, and nothing else. -/
structure Halt (c b : Spot) : Prop where
  place : b.x = c.x
  screen : b.l = c.l
  timer : b.k = c.k
  speed : 0 ≤ b.s ∧ b.s ≤ 255
  owes : b.s ≤ c.s ∧ b.owes = c.owes ∨ c.s < 0 ∧ b.owes ≤ 1
  warm : b.warm = c.warm
  quick : b.quick = true → c.quick = true ∨ 6400 ≤ c.s ∨ c.s < -6144

theorem low_debt (h1 : 1 ≤ j) (h2 : K.lo ≤ j) : 255 + K.debt 1 ≤ K.lift j - K.short j := by
  by_cases w : 15 ≤ j
  · have := deep K w; have : K.debt 1 ≤ 152 := by cases K <;> decide
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h1
  have z := K.lift_z n
  have k : K = .first ∨ K = .cold ∨ K = .hot := by cases K <;> simp [Kind.lo] at h2 ⊢ <;> omega
  rw [Nat.add_comm 1 n]
  rcases k with rfl | rfl | rfl <;> rw [Kind.lift_succ] <;> simp only [Kind.short, Kind.fast, Kind.debt, Kind.w, Kind.z, up, Nat.zero_sub] at * <;> split <;> omega

theorem Lagging.halt (h : Lagging C m c) (p : Halt c b) : Lagging C m b := by
  obtain ⟨K, f, i, j, x0, l0, le, h, r⟩ := h
  have ps := p.speed
  have back := r.back
  refine ⟨K, f, i, j, x0, l0, le, h, ⟨by rw [p.place]; exact r.place, by rw [p.screen]; exact r.screen, by rw [p.screen]; exact r.rim, by unfold Spot.dist; rw [p.place, p.screen]; exact r.dist, ?_,
    by rw [p.timer]; exact r.timer, fun k => p.warm.trans (r.calm k), by omega, fun n q => ?_, r.late⟩⟩
  · have := r.speed
    rcases p.owes with ⟨s, o⟩ | ⟨s, o⟩
    · rw [o]; omega
    · have := low_debt (K := K) (j := j) (by omega) r.late
      have : K.debt b.owes ≤ K.debt 1 := by
        have := K.small; unfold Kind.debt; exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  · rcases p.quick q with q | q | q
    · exact r.quick n q
    · have sp := r.speed
      have b0 : 0 ≤ K.debt c.owes := by have := K.small; unfold Kind.debt; exact Int.mul_nonneg (by omega) (by omega)
      have k0 : 0 ≤ K.short j := by unfold Kind.short; omega
      exact long K n (by omega)
    · omega

/-! ## A wall close to the goal -/

/-- The greatest way in `n` movements from a stand. -/
def fling : Nat → Int
  | 0 => 0
  | n + 1 => fling n + 16 * ((255 + 456 * ((n : Int) + 1)) / 256)
theorem fling_mono {n k : Nat} (h : n ≤ k) : fling n ≤ fling k := by
  induction h with
  | refl => exact Int.le_refl _
  | @step k _ ih => exact Int.le_trans ih (by show _ ≤ fling k + _; omega)

/-- Up to 16 movements that is at most a pixel for each. -/
theorem fling_slow {k : Nat} (h : k ≤ 16) : fling k ≤ 256 * k := by
  have : ∀ k ∈ List.range 17, fling k ≤ 256 * (k : Int) := by decide
  exact this k (List.mem_range.2 (by omega))

/-- He was in `o`, at pixel `P` or further, after `m1` movements; `n` movements have followed, `k` of them since the last push. Each of them has cost him a pixel at least, or there have been 17. -/
def Stuck (C : Course) (P : Int) (m : Nat) (a : Spot) : Prop := P - 2 ≤ a.l ∨
  ∃ m1 n o, m1 + n ≤ m ∧ Lagging C m1 o ∧ 256 * P ≤ o.x ∧ o.l ≤ a.l ∧ (17 ≤ n ∨ ∃ k ≤ n,
    256 * a.l + 255 ≤ o.x + 256 * ((n : Int) - k) + fling k ∧ a.x ≤ o.x + 256 * ((n : Int) - k) + fling k ∧ a.s ≤ 255 + 456 * k)
/-- **After at most `m` movements**, with the wall at `P`. The screen's edge may also have come close to `P`. -/
def Slow (C : Course) (P : Int) (m : Nat) (a : Spot) : Prop := Lagging C m a ∨ Stuck C P m a

/-- The push of a wall: one up to `Course.wall`, or one by a pixel from pixel `P` or further; to the right only if his routine has given him no speed to the right. -/
def Shove (C : Course) (P t : Int) (c b : Spot) : Prop :=
  Push C.wall c b ∨ 256 * P ≤ c.x ∧ (b.x = c.x - 256 ∨ t ≤ 255 ∧ b.x = c.x + 256) ∧ b.l = c.l ∧ 0 ≤ b.s ∧ b.s ≤ 255

theorem Stuck.go (hP : C.wall + 2 ≤ P) (h : Stuck C P m a) (g : Go a c t) (p : b = c ∨ Halt c b ∨ Shove C P t c b) : Stuck C P (m + 1) b := by
  have sc := g.screen
  have bl : b.l = c.l := by
    rcases p with rfl | p | p | p
    · rfl
    · exact p.screen
    · exact p.screen
    · exact p.2.2.1
  rcases h with h | ⟨m1, n, o, le, q, x, l, w⟩
  · exact .inl (by omega)
  refine .inr ⟨m1, n + 1, o, by omega, q, x, by omega, ?_⟩
  by_cases n17 : 17 ≤ n + 1
  · exact .inl n17
  obtain ⟨k, kn, rim, y, s⟩ := w.resolve_left (by omega)
  have rise := g.rise; have pl := g.place; have sp := g.speed; have mv := g.moves
  have f1 : fling (k + 1) = fling k + 16 * ((255 + 456 * ((k : Int) + 1)) / 256) := rfl
  have f0 := fling_mono (Nat.zero_le k)
  have f00 : fling 0 = 0 := rfl
  have s0 := fling_slow (show k ≤ 16 by omega)
  have s1 := fling_slow (show k + 1 ≤ 16 by omega)
  have ps : c.s ≤ 255 + 456 * ((k + 1 : Nat) : Int) := by rcases sp with h | h <;> omega
  have cx : c.x ≤ o.x + 256 * ((n : Int) - k) + fling (k + 1) ∨ c.x ≤ 256 * c.l + 255 := pl.imp (fun k => by omega) id
  have r : 256 * c.l + 255 ≤ o.x + 256 * ((n : Int) - k) + fling (k + 1) := by
    rcases mv with v | v
    · omega
    · unfold Spot.dist at v; omega
  have on (e : b.x ≤ c.x) (v : b.s ≤ 255 + 456 * ((k + 1 : Nat) : Int)) :
      ∃ k' ≤ n + 1, 256 * b.l + 255 ≤ o.x + 256 * (((n + 1 : Nat) : Int) - k') + fling k' ∧ b.x ≤ o.x + 256 * (((n + 1 : Nat) : Int) - k') + fling k' ∧ b.s ≤ 255 + 456 * (k' : Int) :=
    ⟨k + 1, by omega, by omega, by omega, v⟩
  right
  rcases p with rfl | p | p | ⟨p0, p1, _, p3, p4⟩
  · exact on (Int.le_refl _) ps
  · have := p.speed; exact on (by rw [p.place]; omega) (by omega)
  · have := p.speed; have pw := p.wall
    exact ⟨0, by omega, by omega, by omega, by omega⟩
  · rcases p1 with p1 | ⟨t0, p1⟩
    · exact on (by omega) (by omega)
    · have : c.x ≤ o.x + 256 * (n : Int) := by
        rcases g.place with e | e
        · omega
        · rcases mv with v | v
          · omega
          · unfold Spot.dist at v; omega
      exact ⟨0, by omega, by omega, by omega, by omega⟩

/-- **One movement**: his routine, and then nothing, a stop or a push. -/
theorem Slow.tick (hP : C.wall + 2 ≤ P) (h : Slow C P m a) (g : Go a c t) (p : b = c ∨ Halt c b ∨ Shove C P t c b) : Slow C P (m + 1) b := by
  rcases h with h | h
  · rcases p with p | p | p | ⟨p0, p1, p2, p3, p4⟩
    · exact .inl (h.go g (.inl p))
    · exact .inl ((h.go g (.inl rfl)).halt p)
    · exact .inl (h.go g (.inr p))
    · refine .inr ?_
      by_cases w : P - 2 ≤ b.l
      · exact .inl w
      have f00 : fling 0 = 0 := rfl
      rcases p1 with p1 | ⟨t0, p1⟩
      · exact .inr ⟨m + 1, 0, c, Nat.le_refl _, h.go g (.inl rfl), p0, by omega, .inr ⟨0, Nat.le_refl _, by omega, by omega, by omega⟩⟩
      · have sc := g.screen
        have : c.x ≤ a.x := by rcases g.place with k | k <;> omega
        exact .inr ⟨m, 1, a, Nat.le_refl _, h, by omega, by omega, .inr ⟨0, by omega, by omega, by omega, by omega⟩⟩
  · exact .inr (h.go hP g p)
theorem Slow.mono {n : Nat} (h : Slow C P m a) (l : m ≤ n) : Slow C P n a :=
  h.imp (·.mono l) (Or.imp id fun ⟨m1, n1, o, le, k⟩ => ⟨m1, n1, o, by omega, k⟩)

/-- The numbers: with the screen's edge at `E` or before, and he at pixel `X` or further. A pixel nearer than `X` may be reached one movement earlier. -/
def slowOk (C : Course) (P X E : Int) (N : Nat) : Bool := lateOk C X (X - E) N && decide (E < P - 2) && decide (P ≤ X ∧ X ≤ P + 17) &&
  (List.range (X - P).toNat).all fun i => lateOk C (P + i) (P + i - E) (N - ((X - P).toNat - i))

/-- **Whoever has the screen far behind him comes late.** -/
theorem Slow.late {X E : Int} {N : Nat} (ok : slowOk C P X E N = true) (h : Slow C P m a) (e : a.l ≤ E) (x : 256 * X ≤ a.x) : N ≤ m := by
  simp only [slowOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨far, hE⟩, hX⟩, rows⟩ := ok
  rcases h with h | h | ⟨m1, n, o, le, q, p, l, w⟩
  · exact h.late far (by unfold Spot.dist; omega) x
  · omega
  · by_cases k : 256 * X ≤ o.x
    · have := q.late far (by unfold Spot.dist; omega) k; omega
    · have r := List.all_eq_true.1 rows (o.x / 256 - P).toNat (List.mem_range.2 (by omega))
      rw [show P + ((o.x / 256 - P).toNat : Int) = o.x / 256 by omega] at r
      have := q.late r (by unfold Spot.dist; omega) (by omega)
      rcases w with w | ⟨k, kn, _, y, _⟩
      · omega
      · by_cases n17 : 17 ≤ n
        · omega
        · have := fling_slow (show k ≤ 16 by omega); omega

#print axioms Slow.tick
#print axioms Slow.late
end Smb.Level.Play.Lag
