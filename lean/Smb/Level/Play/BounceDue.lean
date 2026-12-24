import Smb.Level.Play.BouncePut

/-!
# How many frames until the struck blocks are at rest

`Due n r`: in at most `n` frames both slots are at rest, that is `$26`, `$27`, `$3EC` and `$3ED` are 0. `TileDue n r`: in at most `n` frames no tile is missing any more; brick pieces may still fly.
Only frames count that are not paused and in which nothing else wrote to the first picture buffer (`quiet`): a score or a coin can hold the updater up for 4 frames (`Due.loud`).

A tile is put back in the first frame in which the first buffer is empty at the updater's turn. The buffer is not emptied when the level loader has filled the second one (`$773` = 6); `wait`
is for how many frames that goes on, from the loader's task `$71F`. `Turn` is what a frame does. Nothing here is about one level.
-/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

instance (k : Two) (r : Ram) : Decidable (Bouncing k r) := inferInstanceAs (Decidable (_ ∨ _))

/-- Slot `k` has a tile to put back, now or when its bounce is over. -/
def Pending (k : Two) (r : Ram) : Prop := Bouncing k r ∨ r (nth 0x3EC k) ≠ 0
instance (k : Two) (r : Ram) : Decidable (Pending k r) := inferInstanceAs (Decidable (_ ∨ _))

def tiles (r : Ram) : Nat := (if Pending 0 r then 1 else 0) + (if Pending 1 r then 1 else 0)

/-- The frames the updater waits when a frame starts with `$773` = 6 and the loader's task `t`. -/
def waitOf (t : UInt8) : Nat := [1, 2, 3, 4, 1, 1, 2, 3, 1].getD t.toNat 1
def wait (r : Ram) : Nat := if r 0x773 = 6 then waitOf (r 0x71F) else 0
theorem waitOf_le (t : UInt8) : waitOf t ≤ 4 := by
  have h : ((List.range 256).all fun t => decide (waitOf t.toUInt8 ≤ 4)) = true := by native_decide
  have := List.all_eq_true.1 h t.toNat (List.mem_range.2 t.toNat_lt)
  simpa using this
theorem wait_le (r : Ram) : wait r ≤ 4 := by unfold wait; split; exact waitOf_le _; omega

/-- With `l` runs left at most. -/
def owed (l : Nat) (r : Ram) : Nat := if l = 0 then (if tiles r = 0 then 0 else 5 * (tiles r - 1) + wait r + 1) else l + 5 * tiles r

def Due (n : Nat) (r : Ram) : Prop := ∃ l, (∀ k, Life k l r) ∧ owed l r ≤ n
def TileDue (n : Nat) (r : Ram) : Prop := ∃ l, (∀ k, Bouncing k r → Life k l r) ∧ owed l r ≤ n

/-- What a frame does that is not paused and in which no block is struck. -/
structure Turn (quiet : Prop) (r r' : Ram) : Prop where
  life : ∀ k n, Life k n r → Life k (n - 1) r'
  turn : ∀ k, Bouncing k r' → Bouncing k r
  flag : ∀ k, r' (nth 0x3EC k) ≠ 0 → Pending k r
  served : quiet → wait r = 0 → (∀ k, r (nth 0x3EC k) = 0) ∨ ∃ k, r (nth 0x3EC k) ≠ 0 ∧ (r' (nth 0x3EC k) = 0 ∨ Bouncing k r)
  wait : quiet → 0 < wait r → wait r' < wait r

theorem Turn.pending {q : Prop} {r r' : Ram} (t : Turn q r r') {k : Two} (h : Pending k r') : Pending k r :=
  h.elim (fun h => .inl (t.turn k h)) (t.flag k)

theorem ite_le {p q : Prop} [Decidable p] [Decidable q] (h : p → q) : (if p then 1 else 0 : Nat) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h hp)]; exact Nat.le_refl _
  · rw [ite_eq_right hp]; exact Nat.zero_le _

theorem Turn.tiles {q : Prop} {r r' : Ram} (t : Turn q r r') : tiles r' ≤ tiles r := Nat.add_le_add (ite_le t.pending) (ite_le t.pending)

theorem tiles_less {q : Prop} {r r' : Ram} (t : Turn q r r') {k : Two} (h : Pending k r) (h' : ¬ Pending k r') : Bounce.tiles r' < Bounce.tiles r := by
  unfold Bounce.tiles
  match k, h, h' with
  | 0, h, h' =>
    have := ite_le (t.pending (k := 1))
    rw [ite_eq_left h, ite_eq_right h']; omega
  | 1, h, h' =>
    have := ite_le (t.pending (k := 0))
    rw [ite_eq_left h, ite_eq_right h']; omega

theorem still_of {k : Two} {r : Ram} (l : Bouncing k r → Life k 0 r) : ¬ Bouncing k r := fun b => by
  have z := (l b).zero
  rcases b with b | b <;> rw [z] at b <;> exact absurd b (by decide)

/-- One frame, for both counts. -/
theorem owed_quiet {q : Prop} {l : Nat} {r r' : Ram} (t : Turn q r r') (hq : q) (s : l = 0 → ∀ k, ¬ Bouncing k r) : owed (l - 1) r' ≤ owed l r - 1 := by
  have a := t.tiles
  have w := wait_le r'
  by_cases l0 : l = 0
  · subst l0
    simp only [owed, ite_true, Nat.zero_sub]
    by_cases w0 : wait r = 0
    · rcases t.served hq w0 with h | ⟨k, h, h'⟩
      · have z : Bounce.tiles r' = 0 := by
          have : ∀ k, ¬ Pending k r' := fun k p => (t.pending p).elim (s rfl k) fun e => e (h k)
          unfold Bounce.tiles; rw [ite_eq_right (this 0), ite_eq_right (this 1)]
        rw [ite_eq_left z]; exact Nat.zero_le _
      · have h' := h'.resolve_right (s rfl k)
        have := tiles_less t (.inr h) (k := k) fun p => p.elim (fun b => s rfl k (t.turn k b)) fun e => e h'
        split
        · exact Nat.zero_le _
        · rw [ite_eq_right (by omega)]; omega
    · have := t.wait hq (by omega)
      split
      · exact Nat.zero_le _
      · rw [ite_eq_right (by omega)]; omega
  · simp only [owed, ite_eq_right l0]
    split
    · split
      · exact Nat.zero_le _
      · omega
    · omega

theorem owed_loud {q : Prop} {l : Nat} {r r' : Ram} (t : Turn q r r') : owed (l - 1) r' ≤ owed l r + 4 := by
  have a := t.tiles
  have w := wait_le r'
  unfold owed
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- **A quiet frame brings them nearer to rest by one.** -/
theorem Due.quiet {q : Prop} {n : Nat} {r r' : Ram} (h : Due n r) (t : Turn q r r') (hq : q) : Due (n - 1) r' := by
  obtain ⟨l, a, b⟩ := h
  refine ⟨l - 1, fun k => t.life k l (a k), ?_⟩
  have := owed_quiet t hq (l := l) fun e k => still_of fun _ => e ▸ a k
  omega
theorem TileDue.quiet {q : Prop} {n : Nat} {r r' : Ram} (h : TileDue n r) (t : Turn q r r') (hq : q) : TileDue (n - 1) r' := by
  obtain ⟨l, a, b⟩ := h
  refine ⟨l - 1, fun k b => t.life k l (a k (t.turn k b)), ?_⟩
  have := owed_quiet t hq (l := l) fun e k => still_of fun b => e ▸ a k b
  omega

/-- **Any other frame sets them back by 4 at most.** -/
theorem Due.loud {q : Prop} {n : Nat} {r r' : Ram} (h : Due n r) (t : Turn q r r') : Due (n + 4) r' := by
  obtain ⟨l, a, b⟩ := h
  have := owed_loud t (l := l)
  exact ⟨l - 1, fun k => t.life k l (a k), by omega⟩
theorem TileDue.loud {q : Prop} {n : Nat} {r r' : Ram} (h : TileDue n r) (t : Turn q r r') : TileDue (n + 4) r' := by
  obtain ⟨l, a, b⟩ := h
  have := owed_loud t (l := l)
  exact ⟨l - 1, fun k b => t.life k l (a k (t.turn k b)), by omega⟩

/-- A paused frame leaves the slots alone, and `$773` is 0 behind it. -/
theorem owed_paused {l : Nat} {r r' : Ram} (e : ∀ k a, a ∈ ([0x26, 0x3EC] : List UInt16) → r' (nth a k) = r (nth a k)) (z : r' 0x773 = 0) : owed l r' ≤ owed l r := by
  have p (k : Two) : Pending k r' ↔ Pending k r := by unfold Pending Bouncing; rw [e k 0x26 (by simp), e k 0x3EC (by simp)]
  have t : tiles r' = tiles r := by unfold tiles; simp only [p]
  have w : wait r' = 0 := by unfold wait; rw [ite_eq_right (by rw [z]; decide)]
  unfold owed; rw [t, w]; split
  · split <;> omega
  · omega
def slotL : List UInt16 := [0x26, 0xA8, 0xBE, 0xD7, 0x43C, 0x3EC]
theorem Due.paused {n : Nat} {r r' : Ram} (h : Due n r) (e : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) (z : r' 0x773 = 0) : Due n r' := by
  obtain ⟨l, a, b⟩ := h
  exact ⟨l, fun k => (a k).congr fun i hi => e k i (by revert i; decide), Nat.le_trans (owed_paused (fun k i hi => e k i (by revert i; decide)) z) b⟩
theorem TileDue.paused {n : Nat} {r r' : Ram} (h : TileDue n r) (e : ∀ k, ∀ a ∈ slotL, r' (nth a k) = r (nth a k)) (z : r' 0x773 = 0) : TileDue n r' := by
  obtain ⟨l, a, b⟩ := h
  exact ⟨l, fun k p => (a k (by unfold Bouncing at p ⊢; rw [e k 0x26 (by simp [slotL])] at p; exact p)).congr fun i hi => e k i (by revert i; decide),
    Nat.le_trans (owed_paused (fun k i hi => e k i (by revert i; decide)) z) b⟩

/-! ## The ends of the count -/

theorem tiles_le (r : Ram) : tiles r ≤ 2 := by unfold tiles; split <;> split <;> omega

/-- **Behind a strike**, or anywhere: the count is never more than this. -/
theorem Due.top {r : Ram} (h : ∀ k, Life k maxRuns r) : Due (maxRuns + 10) r := by
  refine ⟨maxRuns, h, ?_⟩
  have := tiles_le r
  unfold owed; rw [ite_eq_right (by decide)]; omega

theorem Life.short {k : Two} {n : Nat} {r : Ram} (h : Life k n r) (b : Bouncing k r) : Life k bounceN r := by
  refine h.imp id fun ⟨m, _, s, hs, a⟩ => ⟨m, ?_, s, hs, a⟩
  rcases List.mem_append.1 hs with hs | hs
  · unfold bounceSpots at hs
    split at hs
    · cases hs
    · omega
  · exfalso
    unfold pieceSpots at hs
    split at hs
    · cases hs
    · obtain ⟨_, _, e⟩ := List.mem_filterMap.1 hs
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at e
      have w := (Spot.at_iff.1 a).1
      rw [← e.2] at w
      have w : r (nth 0x26 k) ∈ ([2, 0x12] : List UInt8) := w
      rcases b with b | b <;> rw [b] at w <;> exact absurd w (by decide)

theorem TileDue.top {r : Ram} (h : ∀ k, Life k maxRuns r) : TileDue (bounceN + 10) r := by
  refine ⟨bounceN, fun k => (h k).short, ?_⟩
  have := tiles_le r
  unfold owed; rw [ite_eq_right (by decide)]; omega

theorem no_tiles {l : Nat} {r : Ram} (h : owed l r ≤ 0) : l = 0 ∧ ∀ k, ¬ Pending k r := by
  unfold owed at h
  split at h
  · split at h
    · rename_i l0 z
      refine ⟨l0, both (fun p => ?_) fun p => ?_⟩
      · unfold tiles at z; rw [ite_eq_left p] at z; omega
      · unfold tiles at z; rw [ite_eq_left p] at z; omega
    · omega
  · omega

/-- **At rest.** -/
theorem Due.done {r : Ram} (h : Due 0 r) : r 0x26 = 0 ∧ r 0x27 = 0 ∧ r 0x3EC = 0 ∧ r 0x3ED = 0 := by
  obtain ⟨l, a, b⟩ := h
  obtain ⟨rfl, p⟩ := no_tiles b
  exact ⟨(a 0).zero, (a 1).zero, Classical.byContradiction fun h => p 0 (.inr h), Classical.byContradiction fun h => p 1 (.inr h)⟩
theorem TileDue.done {r : Ram} (h : TileDue 0 r) (k : Two) : ¬ Bouncing k r ∧ r (nth 0x3EC k) = 0 := by
  obtain ⟨l, _, b⟩ := h
  have p := (no_tiles b).2 k
  exact ⟨fun h => p (.inl h), Classical.byContradiction fun h => p (.inr h)⟩
theorem Due.rest {r : Ram} (h : r 0x26 = 0 ∧ r 0x27 = 0 ∧ r 0x3EC = 0 ∧ r 0x3ED = 0) : Due 0 r := by
  obtain ⟨a, b, c, d⟩ := h
  have p : ∀ k, ¬ Pending k r := both
    (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (a.symm.trans p) (by decide)) fun p => p c)
    (fun p => p.elim (fun p => by rcases p with p | p <;> exact absurd (b.symm.trans p) (by decide)) fun p => p d)
  refine ⟨0, both (.inl a) (.inl b), ?_⟩
  unfold owed tiles; rw [ite_eq_right (p 0), ite_eq_right (p 1)]; simp
theorem Due.tile {n : Nat} {r : Ram} (h : Due n r) : TileDue n r := let ⟨l, a, b⟩ := h; ⟨l, fun k _ => a k, b⟩
theorem Due.mono {n n' : Nat} {r : Ram} (h : Due n r) (e : n ≤ n') : Due n' r := let ⟨l, a, b⟩ := h; ⟨l, a, Nat.le_trans b e⟩
theorem TileDue.mono {n n' : Nat} {r : Ram} (h : TileDue n r) (e : n ≤ n') : TileDue n' r := let ⟨l, a, b⟩ := h; ⟨l, a, Nat.le_trans b e⟩

#print axioms Due.quiet
#print axioms TileDue.loud
#print axioms TileDue.top
end Smb.Level.Play.Bounce
