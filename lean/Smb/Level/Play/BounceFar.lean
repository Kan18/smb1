import Smb.Level.Play.BounceDue

/-!
# Struck blocks are at rest before he has gone a certain way

He strikes a block at the place `lastHit` or left of it, and goes at most `stride` in a frame. `Restful` is carried: the blocks are at rest, or his place and the way he can go in the frames that are left
do not reach `rim`. A frame in which something scores sets the blocks back by 4 (`Due.loud`), so it counts for 5 frames; `s` is a bound for how many such frames are still to come.

`Advance` is what a tick has to say. Nothing here is about one level: `Range` has the level's numbers, and `Range.fits` is what they have to satisfy.
-/
namespace Smb.Level.Play.Bounce

/-- The level's numbers, places in 1/256 pixel. -/
structure Range where
  /-- The last place at which he can strike a block. -/
  lastHit : Nat
  /-- From here on the blocks are at rest. -/
  rim : Nat
  /-- So many frames can still score when he strikes. -/
  scores : Nat
  /-- The way of one frame. -/
  stride : Nat := 640

/-- The way is long enough: the frame of the strike, the longest flight with both tiles, and the scores. -/
def Range.Fits (R : Range) : Prop := R.lastHit + R.stride * (1 + (maxRuns + 10) + 5 * R.scores) ≤ R.rim

/-- All four cells are 0. -/
def AtRest (r : Ram) : Prop := r 0x26 = 0 ∧ r 0x27 = 0 ∧ r 0x3EC = 0 ∧ r 0x3ED = 0

variable {R : Range} {place : Ram → Nat} {r r' : Ram} {s s' : Nat}

/-- **What is carried.** `place` is his place, `s` bounds the frames that can still score. -/
def Restful (R : Range) (place : Ram → Nat) (s : Nat) (r : Ram) : Prop := s ≤ R.scores ∧ (AtRest r ∨ ∃ d, Due d r ∧ place r + R.stride * (d + 5 * s) ≤ R.rim)

/-- **What a tick does.** -/
inductive Advance (R : Range) (place : Ram → Nat) (s s' : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) (sent : r' 0x773 = 0) (goes : place r' ≤ place r) (few : s' ≤ s)
  | quiet {q : Prop} (turn : Turn q r r') (hq : q) (goes : place r' ≤ place r + R.stride) (few : s' ≤ s)
  | loud {q : Prop} (turn : Turn q r r') (goes : place r' ≤ place r + R.stride) (few : s' + 1 ≤ s)
  | strike (life : ∀ k, Life k maxRuns r') (near : place r ≤ R.lastHit) (goes : place r' ≤ place r + R.stride) (few : s' ≤ s)

theorem AtRest.turn {q : Prop} (h : AtRest r) (t : Turn q r r') : AtRest r' := by
  obtain ⟨a, b, c, d⟩ := h
  have life : ∀ k, r' (nth 0x26 k) = 0 := fun k => (t.life k 0 (both (P := fun k => Life k 0 r) (.inl a) (.inl b) k)).zero
  have quiet : ∀ k, ¬ Pending k r := both
    (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (a.symm.trans p) (by decide)) fun p => p c)
    (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (b.symm.trans p) (by decide)) fun p => p d)
  have flag : ∀ k, r' (nth 0x3EC k) = 0 := fun k => Classical.byContradiction fun e => quiet k (t.flag k e)
  exact ⟨life 0, life 1, flag 0, flag 1⟩

theorem AtRest.same (h : AtRest r) (e : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) : AtRest r' :=
  ⟨(e 0 0x26 (by simp [slotL])).trans h.1, (e 1 0x26 (by simp [slotL])).trans h.2.1, (e 0 0x3EC (by simp [slotL])).trans h.2.2.1, (e 1 0x3EC (by simp [slotL])).trans h.2.2.2⟩

theorem less_way {m a b c d p p' rim : Nat} (h : p + m * (a + 5 * b) ≤ rim) (e : c + 5 * d ≤ a + 5 * b) (g : p' ≤ p) : p' + m * (c + 5 * d) ≤ rim :=
  Nat.le_trans (Nat.add_le_add g (Nat.mul_le_mul_left m e)) h
theorem one_way {m a b c d p p' rim : Nat} (h : p + m * (a + 5 * b) ≤ rim) (e : c + 5 * d + 1 ≤ a + 5 * b) (g : p' ≤ p + m) : p' + m * (c + 5 * d) ≤ rim := by
  have := Nat.mul_le_mul_left m e
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- **A tick keeps it.** -/
theorem Restful.next (F : R.Fits) (h : Restful R place s r) (a : Advance R place s s' r r') : Restful R place s' r' := by
  obtain ⟨hs, h⟩ := h
  cases a with
  | paused same sent goes few =>
    refine ⟨Nat.le_trans few hs, h.imp (·.same same) fun ⟨d, D, w⟩ => ⟨d, D.paused same sent, less_way w (by omega) goes⟩⟩
  | quiet turn hq goes few =>
    refine ⟨Nat.le_trans few hs, ?_⟩
    rcases h with h | ⟨d, D, w⟩
    · exact .inl (h.turn turn)
    · by_cases z : d = 0
      · subst z; exact .inl (AtRest.turn D.done turn)
      · exact .inr ⟨d - 1, D.quiet turn hq, one_way w (by omega) goes⟩
  | loud turn goes few =>
    refine ⟨by omega, ?_⟩
    rcases h with h | ⟨d, D, w⟩
    · exact .inl (h.turn turn)
    · exact .inr ⟨d + 4, D.loud turn, one_way w (by omega) goes⟩
  | strike life near goes few =>
    refine ⟨Nat.le_trans few hs, .inr ⟨_, Due.top life, ?_⟩⟩
    unfold Range.Fits at F
    exact one_way (Nat.le_trans (Nat.add_le_add_right near _) F) (by omega) goes

/-- **Behind the rim they are at rest.** -/
theorem Restful.rest (h : Restful R place s r) (far : R.rim < place r) : AtRest r := h.2.resolve_right fun ⟨_, _, w⟩ => by omega

theorem Restful.start (h : AtRest r) (hs : s ≤ R.scores) : Restful R place s r := ⟨hs, .inl h⟩

#print axioms Restful.next
#print axioms Restful.rest
end Smb.Level.Play.Bounce
