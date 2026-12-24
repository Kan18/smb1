import Smb.Level.Play.LaunchStep

/-!
# How far left Mario can get in the first 31 frames of play

He starts at rest, 40 pixels in, and faces right. The check goes through every way to press the pad, as `Smb.Exec.Launch`
does, but adds up what he moves to the left, and forgets the frames of air. He loses at most 39 pixels, so he never gets to
the left edge of the screen.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X stepX stopped)

/-- What a frame at speed `v` moves him to the left, in 1/256 pixels. -/
def leftOf (v : UInt8) : Nat := if 128 ≤ v.toNat then (256 - v.toNat) * 16 else 0

/-- The most he may move to the left: 39 of the 40 pixels. -/
def leeway : Nat := 9984

/-- The speed cells behind a frame with his routine, on the ground or in the air. -/
def leftSteps (x : LX) : List LX := (airYs x ++ groundYs x).map fun y => stoppedL y y.v

/-- The next layer, without the states that cannot use up `leeway` in the `left` frames after. -/
def leftNext (left : Nat) (l : List (LX × Nat)) : List (LX × Nat) :=
  let h := l.foldl (init := (∅ : Std.HashMap LX Nat)) fun m e => (e.1 :: leftSteps e.1).foldl (init := m) fun m y =>
    let q := e.2 + leftOf y.v
    if q + 640 * left ≤ leeway then m else match m[y]? with
      | some r => if r < q then m.insert y q else m
      | none => m.insert y q
  h.toList

/-- A step from an entry is in the next layer with at least its loss, or has room left for good. -/
def leftOk (left : Nat) (l next : List (LX × Nat)) : Bool :=
  let m : Std.HashMap LX Nat := next.foldl (fun m e => m.insert e.1 e.2) ∅
  l.all fun e => decide (e.2 ≤ leeway) && (e.1 :: leftSteps e.1).all fun y => decide (e.2 + leftOf y.v + 640 * left ≤ leeway) ||
    match m[y]? with
    | some r => decide (e.2 + leftOf y.v ≤ r)
    | none => false

/-- `n` frames are left behind the layer `l`. -/
def leftAll : Nat → List (LX × Nat) → Bool
  | 0, l => l.isEmpty
  | n + 1, l => let next := leftNext n l; leftOk n l next && leftAll n next

theorem left_ok : leftAll frames [(start.x, 0)] = true := by native_decide

/-- **How far left he is in frame `i`**, `p` being his position in 1/256 pixels: the check goes on from here. -/
def Left (i p : Nat) (x : X) : Prop :=
  ∃ l, leftAll (frames - i) l = true ∧ ((∃ g, (ofX x, g) ∈ l ∧ 10240 ≤ p + g) ∨ 256 + 640 * (frames - i) ≤ p)

theorem Left.start {p : Nat} {x : X} (hx : ofX x = Smb.Exec.Launch.start.x) (hp : 10240 ≤ p) : Left 0 p x :=
  ⟨_, left_ok, .inl ⟨0, by rw [hx]; exact List.mem_singleton.2 rfl, hp⟩⟩

theorem fold_mem (L : List (LX × Nat)) (m0 : Std.HashMap LX Nat) {t : LX} {r : Nat}
    (h : (L.foldl (fun m e => m.insert e.1 e.2) m0)[t]? = some r) : m0[t]? = some r ∨ (t, r) ∈ L := by
  induction L generalizing m0 with
  | nil => exact .inl h
  | cons a L ih =>
    rcases ih _ h with h1 | h1
    · rw [Std.HashMap.getElem?_insert] at h1
      split at h1
      · rename_i he
        have h2 : a.1 = t := eq_of_beq he
        have h3 : a.2 = r := Option.some.inj h1
        exact .inr (List.mem_cons.2 (.inl (by cases a; simp_all)))
      · exact .inl h1
    · exact .inr (List.mem_cons_of_mem _ h1)

theorem leftOf_le {v : UInt8} (h : Smb.Bound.SpeedLink.speedOk v = true) : leftOf v ≤ 640 := by
  have hv := v.toNat_lt
  simp only [Smb.Bound.SpeedLink.speedOk, Bool.or_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
  unfold leftOf
  split <;> simp_all <;> omega

/-- He keeps a pixel from the edge. -/
theorem Left.room {i p : Nat} {x : X} (h : Left i p x) : 256 ≤ p := by
  obtain ⟨l, ok, ⟨g, hg, pg⟩ | h⟩ := h
  · cases hn : frames - i with
    | zero => rw [hn] at ok; rw [leftAll, List.isEmpty_iff] at ok; rw [ok] at hg; exact absurd hg List.not_mem_nil
    | succ n =>
      rw [hn] at ok
      simp only [leftAll, leftOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
      have := (ok.1 _ hg).1
      simp only [leeway] at this
      omega
  · omega

/-- One frame. -/
theorem Left.move {i p p' : Nat} {x x' : X} (h : Left i p x) (hi : i < frames) (ht : ofX x' ∈ ofX x :: leftSteps (ofX x))
    (hp : p ≤ p' + leftOf x'.v) (ok : Smb.Bound.SpeedLink.speedOk x'.v = true) : Left (i + 1) p' x' := by
  have l640 := leftOf_le ok
  obtain ⟨l, chk, h⟩ := h
  have n : frames - i = (frames - (i + 1)) + 1 := by omega
  rw [n] at chk
  simp only [leftAll, Bool.and_eq_true] at chk
  refine ⟨_, chk.2, ?_⟩
  rcases h with ⟨g, hg, pg⟩ | h
  · have k := chk.1
    simp only [leftOk, List.all_eq_true, Bool.and_eq_true] at k
    have k := (k _ hg).2 _ ht
    have e : (ofX x').v = x'.v := rfl
    rw [e] at k
    simp only [Bool.or_eq_true, decide_eq_true_eq] at k
    rcases k with k | k
    · simp only [leeway] at k; exact .inr (by omega)
    · split at k
      · rename_i r hr
        rcases fold_mem _ _ hr with h1 | h1
        · simp at h1
        · exact .inl ⟨r, h1, by have := of_decide_eq_true k; omega⟩
      · simp at k
  · exact .inr (by omega)

theorem left_ground {x : X} {st lr ab timer sb coll area : UInt8} (hc : coll &&& 3 = 3) (ha : area ≠ 0)
    (ground : st = 0 → lr = lrOf sb ∧ ab = sb &&& 0xC0) (air : st ≠ 0 → lr ≤ 3) {y : X} (hy : y = stepX x st lr area ab timer 8 sb coll) :
    ofX (stopped y y.v) ∈ leftSteps (ofX x) := by
  refine List.mem_map.2 ⟨ofX y, ?_, rfl⟩
  subst hy
  by_cases s0 : st = 0
  · obtain ⟨rfl, rfl⟩ := ground s0
    subst s0
    exact List.mem_append_right _ (ground_mem hc ha)
  · exact List.mem_append_left _ (air_mem s0 (air s0) hc ha)

/-! ## The right side -/

def rightOk (ls : Array Layer) : Bool := (List.range 32).all fun i => ls[i]!.toList.all fun e => decide (e.2 < 10240)

theorem right_ok : rightOk launchLayers = true := by native_decide

theorem rightOk_mem {ls : Array Layer} (h : rightOk ls = true) {i : Nat} (hi : i < 32) {e : LS × Nat} (he : e ∈ ls[i]!.toList) : e.2 < 10240 :=
  of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 hi)) _ he)

/-- In the launch he gets no further than 40 pixels from where he starts. -/
theorem Launch.short {base i p : Nat} {x : X} {a : Nat} (h : Launch base i p x a) (hi : i ≤ frames) : p < base + 10240 := by
  rcases h.2 with ⟨g, hg, pg⟩ | h
  · have := rightOk_mem right_ok (by simp only [frames] at hi; omega) hg
    simp only at this
    omega
  · simp only [goal] at h; omega

#print axioms Left.move
#print axioms Launch.short
end Smb.Level.Play
