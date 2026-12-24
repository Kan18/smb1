import Smb.Level.Play.Checks

/-!
# Interruptions cost him more than they can gain

Between two frames Mario is in normal control ($0E = 8), grows ($0E = 9), takes a fire flower ($0E = $C), is hurt ($0E = $A) or
dies ($0E = $B, then 6). Each of the middle three starts with the timer `$747` at `$FF` and takes a frame for each step of it.
`Pot k n` says that he is `k` behind the 640 a frame that he can make at best: while he stands still `k` grows by 640 a
frame, and once an interruption is over it is at least `37120`, 58 frames. An injury's later frames move him, by at most 768
while his size changes, but they come after 15 frames at rest.

`Before n r` is the invariant at the start of frame `n`; `Halfway` is the same at the enemies, where a tail starts. Nothing
here is about one level.
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Stride Fall
open Smb.Bound.SpeedLink (HC hc speedOk)
open Smb.Bound.Opening33 (X readX)

/-- He is `k` behind 640 a frame. -/
def Pot (k n : Nat) (r : Ram) : Prop := pace r + k ≤ 40 * 256 + 640 * n

/-- How far behind he is when an injury's timer is at `u`. -/
def hurtCost (u : Nat) : Nat := if 0xF0 ≤ u then 37120 + 640 * (255 - u) else 46720 - 128 * (240 - u)

/-- The change of size, which starts when the timer is at `t`, is over, or its count keeps up with the timer. -/
def Size (t : Nat) (r : Ram) : Prop :=
  r 0x70B = 0 ∨ r 0x70B = 1 ∧ (r 0x747).toNat ≤ t ∧ t + 1 ≤ 4 * (r 0x70D).toNat + (r 0x09 &&& 3).toNat + (r 0x747).toNat ∧ (r 0x70D).toNat ≤ 9

/-- The same behind the timers, before the count's own step, which comes every fourth frame. -/
def SizeMid (t : Nat) (r : Ram) : Prop :=
  r 0x70B = 0 ∨ r 0x70B = 1 ∧ (r 0x747).toNat ≤ t ∧
    t + 1 ≤ 4 * (r 0x70D).toNat + (if r 0x09 &&& 3 = 0 then 4 else (r 0x09 &&& 3).toNat) + (r 0x747).toNat ∧ (r 0x70D).toNat ≤ 9

/-- He is off to somewhere else: he falls out of the screen, or he goes into a pipe. -/
def Down (r : Ram) : Prop := r 0x0E = 6 ∨ r 0x0E = 3

theorem Down.congr {r r' : Ram} (h : Down r) (e : r' 0x0E = r 0x0E) : Down r' := by unfold Down; rw [e]; exact h

/-- An interruption that he survives. -/
def Stopped (sz : Nat → Ram → Prop) (n : Nat) (r : Ram) : Prop :=
  (r 0x0E = 9 ∧ 0xC5 ≤ (r 0x747).toNat ∧ Pot (640 * (255 - (r 0x747).toNat)) n r ∧ sz 0xF8 r) ∨
  (r 0x0E = 0xC ∧ 0xC1 ≤ (r 0x747).toNat ∧ Pot (640 * (255 - (r 0x747).toNat)) n r ∧ r 0x70B = 0) ∨
  (r 0x0E = 0xA ∧ 0xC9 ≤ (r 0x747).toNat ∧ Pot (hurtCost (r 0x747).toNat) n r ∧ sz 0xF0 r)

/-- In normal control after an interruption. -/
structure Back (n : Nat) (r : Ram) : Prop where
  pot : Pot 37120 n r
  timer : r 0x747 = 0
  size : r 0x70B = 0

/-- What is known of frames in normal control from the start, for `N` frames. -/
structure Runner (lane N : Nat) (F : Nat → X → Nat → Prop) : Prop where
  move : ∀ {n x p x' p'}, n < N → F n x p → Paced x p x' p' → F (n + 1) x' p'
  short : ∀ {n x p}, n ≤ N → F n x p → p < lane * 256
  slow : ∀ {n x p}, F n x p → p ≤ 40 * 256 + 640 * n

/-- In normal control from the start, his speed perhaps about to be set to 0. -/
structure Open (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop where
  run : ∀ v, v = r 0x57 ∨ v = 0 → F n { readX r with v } (pace r)
  timer : r 0x747 = 0
  size : r 0x70B = 0
  star : r 0x756 = 0

/-- **Between frames.** -/
def Before (F : Nat → X → Nat → Prop) (n : Nat) (r : Ram) : Prop :=
  Down r ∨ r 0x0E = 0xB ∧ r 0x756 = 0 ∨ Hale r ∧ (Stopped Size n r ∨ r 0x0E = 8 ∧ Back n r ∨ r 0x0E = 8 ∧ Open F n r)

/-! ## Nothing happens -/

section
variable {F : Nat → X → Nat → Prop} {lane N n k : Nat} {r r' : Ram}

theorem Pot.drift (h : Pot k n r) (d : Drift r r') : Pot k n r' := by unfold Pot at *; rw [d.pace]; exact h
theorem Pot.later (h : Pot k n r) : Pot k (n + 1) r := by unfold Pot at *; omega

/-- The cells that tell the phase, but for the count `$70D`. -/
def tells : List UInt16 := [0x0E, 0x747, 9, 0x70B]

theorem Stopped.drift {sz : Nat → Ram → Prop} (h : Stopped sz n r) (d : Drift r r') (e : ∀ a ∈ tells, r' a = r a)
    (hs : ∀ t, sz t r → sz t r') : Stopped sz n r' := by
  have e1 := e 0x0E (by decide)
  have e2 := e 0x747 (by decide)
  have e3 := e 0x70B (by decide)
  unfold Stopped
  rw [e1, e2, e3]
  rcases h with ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩
  · exact .inl ⟨a, b, c.drift d, hs _ s⟩
  · exact .inr (.inl ⟨a, b, c.drift d, s⟩)
  · exact .inr (.inr ⟨a, b, c.drift d, hs _ s⟩)

theorem Size.congr {t : Nat} (h : Size t r) (e : ∀ a ∈ tells, r' a = r a) (e' : r 0x70B = 0 ∨ r' 0x70D = r 0x70D) : Size t r' := by
  unfold Size
  rw [e 0x747 (by decide), e 9 (by decide), e 0x70B (by decide)]
  rcases e' with e' | e'
  · exact .inl e'
  · rw [e']; exact h

theorem Open.drift (h : Open F n r) (d : Drift r r') (e : ∀ a ∈ [0x747, 0x70B, 0x756], r' a = r a) : Open F n r' := by
  refine ⟨fun v hv => ?_, by rw [e _ (by decide)]; exact h.timer, by rw [e _ (by decide)]; exact h.size, by rw [e _ (by decide)]; exact h.star⟩
  rw [d.pace, d.speeds]
  refine h.run v ?_
  rcases hv with rfl | rfl
  · exact d.speed
  · exact .inr rfl

/-- Between frames nothing happens. -/
theorem Before.drift (h : Before F n r) (d : Drift r r') (e : ∀ a ∈ tells, r' a = r a) (e' : r 0x70B = 0 ∨ r' 0x70D = r 0x70D)
    (e6 : (∀ v, F n v (pace r) → False) ∨ r' 0x756 = r 0x756 ∨ Back n r)
    (eB : r' 0x756 = r 0x756 ∨ r' 0x756 = 0 ∨ r 0x0E ≠ 0xB) : Before F n r' := by
  have e1 := e 0x0E (by decide)
  unfold Before Down
  rw [e1]
  rcases h with h | h | ⟨g, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨h.1, by rcases eB with e | e | e; exact e.trans h.2; exact e; exact absurd h.1 e⟩)
  refine .inr (.inr ⟨d.hale g, ?_⟩)
  have back (b : Back n r) : Back n r' := ⟨b.pot.drift d, by rw [e _ (by decide)]; exact b.timer, by rw [e _ (by decide)]; exact b.size⟩
  rcases h with h | ⟨h8, h⟩ | ⟨h8, h⟩
  · exact .inl (h.drift d e fun t s => s.congr e e')
  · exact .inr (.inl ⟨h8, back h⟩)
  · rcases e6 with e6 | e6 | e6
    · exact absurd (h.run _ (.inl rfl)) (e6 _)
    · refine .inr (.inr ⟨h8, h.drift d fun a ha => ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact e _ (by decide)
      · exact e _ (by decide)
      · exact e6
    · exact .inr (.inl ⟨h8, back e6⟩)

/-- A frame passes in which nothing happens: the game is paused. -/
theorem Before.later (R : Runner lane N F) (hn : n < N) (h : Before F n r) : Before F (n + 1) r := by
  rcases h with h | h | ⟨g, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ⟨g, ?_⟩)
  rcases h with h | ⟨h8, h⟩ | ⟨h8, h⟩
  · left
    rcases h with ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩ | ⟨a, b, c, s⟩
    · exact .inl ⟨a, b, c.later, s⟩
    · exact .inr (.inl ⟨a, b, c.later, s⟩)
    · exact .inr (.inr ⟨a, b, c.later, s⟩)
  · exact .inr (.inl ⟨h8, h.pot.later, h.timer, h.size⟩)
  · refine .inr (.inr ⟨h8, fun v hv => ?_, h.timer, h.size, h.star⟩)
    exact R.move hn (h.run v hv) (paced_rest (x := { readX r with v }) (.inl rfl))
end

/-! ## The timers -/

theorem count_9 (x : UInt8) : (x + 1) &&& 3 = 0 ∧ x &&& 3 = 3 ∨ (x + 1) &&& 3 ≠ 0 ∧ x &&& 3 ≠ 3 ∧ ((x + 1) &&& 3).toNat = (x &&& 3).toNat + 1 := by
  have h : ((x + 1) &&& 3 = 0 ∧ x &&& 3 = 3) ∨ ((x + 1) &&& 3 ≠ 0 ∧ x &&& 3 ≠ 3 ∧ (x + 1) &&& 3 = (x &&& 3) + 1 ∧ x &&& 3 ≤ 2) := by bv_decide
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · refine .inr ⟨h1, h2, ?_⟩
    have := UInt8.le_iff_toNat_le.1 h4
    have e2 : (2 : UInt8).toNat = 2 := rfl
    rw [h3, UInt8.toNat_add]
    have e1 : (1 : UInt8).toNat = 1 := rfl
    omega

theorem ticked {r r' : Ram} (h : Tocked r r') : (r' 0x747).toNat + 1 = (r 0x747).toNat := by
  have := UInt8.le_iff_toNat_le.1 h.1
  have e1 : (1 : UInt8).toNat = 1 := rfl
  have e2 : (2 : UInt8).toNat = 2 := rfl
  rw [h.2.1, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by omega))]
  omega

/-- The count against the timer, one frame on. -/
theorem Size.tick {t : Nat} {r r' : Ram} (h : Size t r) (u : (r' 0x747).toNat + 1 = (r 0x747).toNat) (c : r' 9 = r 9 + 1)
    (b : r' 0x70B = r 0x70B) (d : r' 0x70D = r 0x70D) : SizeMid t r' := by
  unfold SizeMid
  rw [b, c, d]
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact .inl h
  · refine .inr ⟨h1, by omega, ?_, h4⟩
    rcases count_9 (r 9) with ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
    · rw [ite_eq_left k1]; rw [k2] at h3
      have : (3 : UInt8).toNat = 3 := rfl
      omega
    · rw [ite_eq_right k1]; omega

/-- Where he stands still for the frame. -/
theorem hurt_still {u : Nat} (h : 0xF0 ≤ u) (h' : u < 255) : hurtCost u = hurtCost (u + 1) + 640 := by
  unfold hurtCost
  rw [ite_eq_left h, ite_eq_left (by omega)]
  omega

/-- Where he may move by 768. -/
theorem hurt_moves {u : Nat} (h : 0xC9 ≤ u) (h' : u < 0xF0) : hurtCost u + 128 = hurtCost (u + 1) := by
  unfold hurtCost
  rw [ite_eq_right (by omega)]
  split <;> omega

theorem hurt_least {u : Nat} (h : 0xC9 ≤ u) (h' : u ≤ 255) : 37120 ≤ hurtCost u := by
  unfold hurtCost
  split <;> omega

#print axioms Before.drift
#print axioms Before.later
#print axioms Size.tick
end Smb.Level.Play
