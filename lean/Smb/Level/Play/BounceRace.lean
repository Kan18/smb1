import Smb.Level.Play.BounceFar

/-!
# Struck blocks and who is in time

`Restful` (BounceFar.lean) adds up the flight of a brick's pieces and the wait for the tiles, and needs a bound for the frames that still score at every moment. Here the two are apart (`Calmed`): the pieces fly at most `maxRuns`
frames, whatever scores, and only the tiles are held up by a score. So the longer of the two counts, not the sum.

The bound for the scores is asked for only up to a charge `until_`: from then on whoever has a block that is not at rest is too late to be at the place `goal` by charge `stop` (`Race.Behind`), and stays so.
`Settled` is carried (`Settled.next`), and at `goal` it says that the blocks are at rest (`Settled.rest`). `Race.Fits` is what the level's numbers have to satisfy.
-/
namespace Smb.Level.Play.Bounce

structure Race extends Range where
  /-- The place in question, and the last charge at which it is of interest that he is there. -/
  goal : Nat
  stop : Nat
  /-- Up to here the scores are bounded. -/
  until_ : Nat

variable {R : Race} {Q : Range} {place : Ram → Nat} {r r' : Ram} {q s s' : Nat} {S : Nat → Ram → Prop}

/-! ## The two counts -/

/-- No tile is missing, none will be. -/
def Laid (r : Ram) : Prop := ∀ k, ¬ Pending k r
/-- **What is carried**: each count is over, or it is before he has reached `rim`. `s` bounds the frames that can still score. -/
structure Calmed (Q : Range) (place : Ram → Nat) (s : Nat) (r : Ram) : Prop where
  few : s ≤ Q.scores
  fly : (∀ k, Life k 0 r) ∨ ∃ l, (∀ k, Life k l r) ∧ place r + Q.stride * l ≤ Q.rim
  tile : Laid r ∨ ∃ d, TileDue d r ∧ place r + Q.stride * (d + 5 * s) ≤ Q.rim

theorem rest_of (h : ∀ k, Life k 0 r) (l : Laid r) : AtRest r :=
  ⟨(h 0).zero, (h 1).zero, Classical.byContradiction fun e => l 0 (.inr e), Classical.byContradiction fun e => l 1 (.inr e)⟩
theorem AtRest.apart (h : AtRest r) : (∀ k, Life k 0 r) ∧ Laid r := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨both (.inl a) (.inl b), both (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (a.symm.trans p) (by decide)) fun p => p c)
    (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (b.symm.trans p) (by decide)) fun p => p d)⟩
theorem laid_of (h : TileDue 0 r) : Laid r := fun k p => p.elim (h.done k).1 fun e => e (h.done k).2
theorem Laid.turn {p : Prop} (h : Laid r) (t : Turn p r r') : Laid r' := fun k e => h k (t.pending e)
theorem Laid.same (h : Laid r) (e : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) : Laid r' := fun k p => h k (by
  unfold Pending Bouncing at *; rw [e k 0x26 (by simp [slotL]), e k 0x3EC (by simp [slotL])] at p; exact p)

/-- The way is long enough for either count from a strike on. -/
structure Range.Wide (Q : Range) : Prop where
  fly : Q.lastHit + Q.stride * (1 + maxRuns) ≤ Q.rim
  tile : Q.lastHit + Q.stride * (1 + (bounceN + 10 + 5 * Q.scores)) ≤ Q.rim

theorem lone_way {m a c p p' rim : Nat} (h : p + m * a ≤ rim) (e : c + 1 ≤ a) (g : p' ≤ p + m) : p' + m * c ≤ rim := by
  have := Nat.mul_le_mul_left m e
  rw [Nat.mul_add, Nat.mul_one] at this; omega

/-- **A tick keeps it.** -/
theorem Calmed.next (F : Q.Wide) (h : Calmed Q place s r) (a : Advance Q place s s' r r') : Calmed Q place s' r' := by
  have flies {p : Prop} (t : Turn p r r') (g : place r' ≤ place r + Q.stride) : (∀ k, Life k 0 r') ∨ ∃ l, (∀ k, Life k l r') ∧ place r' + Q.stride * l ≤ Q.rim := by
    rcases h.fly with f | ⟨l, f, w⟩
    · exact .inl fun k => t.life k 0 (f k)
    · by_cases z : l = 0
      · subst z; exact .inl fun k => t.life k 0 (f k)
      · exact .inr ⟨l - 1, fun k => t.life k l (f k), lone_way w (by omega) g⟩
  cases a with
  | paused same sent goes few =>
    refine ⟨Nat.le_trans few h.few, h.fly.imp (fun f k => (f k).congr fun i hi => same k i (by revert i; decide)) fun ⟨l, f, w⟩ => ⟨l, fun k => (f k).congr fun i hi => same k i (by revert i; decide), by omega⟩,
      h.tile.imp (·.same same) fun ⟨d, D, w⟩ => ⟨d, D.paused same sent, less_way w (by omega) goes⟩⟩
  | quiet turn hq goes few =>
    refine ⟨Nat.le_trans few h.few, flies turn goes, ?_⟩
    rcases h.tile with l | ⟨d, D, w⟩
    · exact .inl (l.turn turn)
    · by_cases z : d = 0
      · subst z; exact .inl ((laid_of D).turn turn)
      · exact .inr ⟨d - 1, D.quiet turn hq, one_way w (by omega) goes⟩
  | loud turn goes few =>
    refine ⟨by have := h.few; omega, flies turn goes, ?_⟩
    rcases h.tile with l | ⟨d, D, w⟩
    · exact .inl (l.turn turn)
    · exact .inr ⟨d + 4, D.loud turn, one_way w (by omega) goes⟩
  | strike life near goes few =>
    have hs := h.few
    refine ⟨Nat.le_trans few hs, .inr ⟨_, life, lone_way (Nat.le_trans (Nat.add_le_add_right near _) F.fly) (by omega) goes⟩,
      .inr ⟨_, TileDue.top life, lone_way (Nat.le_trans (Nat.add_le_add_right near _) F.tile) (by omega) goes⟩⟩

/-- **Behind the rim they are at rest**; and so they are where he is less than a frame's way in front of it. -/
theorem Calmed.rest (h : Calmed Q place s r) (far : Q.rim < place r + Q.stride) : AtRest r := by
  have m {a : Nat} (z : a ≠ 0) : Q.stride ≤ Q.stride * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero z)
  refine rest_of ?_ ?_
  · rcases h.fly with f | ⟨l, f, w⟩
    · exact f
    · by_cases z : l = 0
      · subst z; exact f
      · have := m z; omega
  · rcases h.tile with f | ⟨d, D, w⟩
    · exact f
    · by_cases z : d = 0
      · subst z; exact laid_of D
      · have := m (a := d + 5 * s) (by omega); omega

theorem Calmed.start (h : AtRest r) (hs : s ≤ Q.scores) : Calmed Q place s r := ⟨hs, .inl h.apart.1, .inl h.apart.2⟩

/-! ## The race -/

/-- He cannot be at `goal` by charge `stop`. -/
def Race.Behind (R : Race) (q p : Nat) : Prop := p + R.stride * (R.stop - q) < R.goal

/-- With a block that is not at rest at charge `until_` he is too late; and so is who strikes one then. -/
structure Race.Fits (R : Race) : Prop where
  way : R.toRange.Wide
  early : R.until_ ≤ R.stop
  late : R.rim + R.stride * (R.stop - R.until_) < R.goal + R.stride
  strike : R.lastHit + R.stride * (R.stop - R.until_) < R.goal

/-- **What is carried**: `S s r` says that at most `s` frames can still score. -/
structure Settled (R : Race) (place : Ram → Nat) (S : Nat → Ram → Prop) (q : Nat) (r : Ram) : Prop where
  first : q ≤ R.until_ → ∃ s, Calmed R.toRange place s r ∧ S s r
  then_ : R.until_ ≤ q → AtRest r ∨ R.Behind q (place r)

theorem Race.Behind.next {p p' : Nat} (h : R.Behind q p) (hq : q < R.stop) (g : p' ≤ p + R.stride) : R.Behind (q + 1) p' := by
  unfold Race.Behind at *
  have e : R.stop - q = (R.stop - (q + 1)) + 1 := by omega
  rw [e, Nat.mul_add, Nat.mul_one] at h; omega

/-- With `until_` reached, the bound for the scores is not needed any more. -/
theorem Calmed.settles (F : R.Fits) (h : Calmed R.toRange place s r) : AtRest r ∨ R.Behind R.until_ (place r) := by
  by_cases f : R.rim < place r + R.stride
  · exact .inl (h.rest f)
  · have := F.late
    exact .inr (by unfold Race.Behind; omega)

/-- **A tick keeps it**: up to `until_` it says what it does to the scores (`Advance`), from then on that is not asked. -/
theorem Settled.next (F : R.Fits) (h : Settled R place S q r) (hq : q < R.stop) (a : q < R.until_ → ∀ s, S s r → ∃ s', Advance R.toRange place s s' r r' ∧ S s' r')
    (b : ∃ s s', Advance R.toRange place s s' r r') : Settled R place S (q + 1) r' := by
  by_cases e : q < R.until_
  · obtain ⟨s, k, l⟩ := h.first (Nat.le_of_lt e)
    obtain ⟨s', A, l'⟩ := a e s l
    have k' := k.next F.way A
    refine ⟨fun _ => ⟨s', k', l'⟩, fun u => ?_⟩
    have : q + 1 = R.until_ := by omega
    rw [this]; exact k'.settles F
  · refine ⟨fun u => by omega, fun _ => ?_⟩
    obtain ⟨_, _, A⟩ := b
    have goes : place r' ≤ place r + R.stride := by
      cases A with
      | paused _ _ g _ => omega
      | quiet _ _ g _ => exact g
      | loud _ g _ => exact g
      | strike _ _ g _ => exact g
    rcases h.then_ (by omega) with h | h
    · cases A with
      | paused same _ _ _ => exact .inl (h.same same)
      | quiet t _ _ _ => exact .inl (h.turn t)
      | loud t _ _ => exact .inl (h.turn t)
      | strike _ near g _ =>
        have := F.strike
        have m : R.stride * (R.stop - q) ≤ R.stride * (R.stop - R.until_) := Nat.mul_le_mul_left _ (by omega)
        exact .inr (Race.Behind.next (p := place r) (by unfold Race.Behind; omega) hq g)
    · exact .inr (h.next hq goes)

theorem Settled.start (h : AtRest r) (hs : s ≤ R.scores) (k : S s r) : Settled R place S q r := ⟨fun _ => ⟨s, .start h hs, k⟩, fun _ => .inl h⟩

/-- **At the goal they are at rest.** -/
theorem Settled.rest (h : Settled R place S q r) (hq : q ≤ R.stop) (far : R.goal ≤ place r) (over : R.rim < R.goal) : AtRest r := by
  by_cases e : q ≤ R.until_
  · obtain ⟨s, k, _⟩ := h.first e
    exact k.rest (by omega)
  · refine (h.then_ (by omega)).resolve_right fun k => ?_
    unfold Race.Behind at k; omega

#print axioms Settled.next
#print axioms Settled.rest
end Smb.Level.Play.Bounce
