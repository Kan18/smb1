import Smb.Level.Play.FromRest
import Smb.Exec.LaunchStill

/-!
# From any set of states with gains, `K` frames of the launch check

`FromSet`: as `FromRest`, for the start set `st` in place of the one state at rest. `p₀` is the place that the gains in `st` count from, and `a` is no less than any of
them. `FromSet.start` needs that his state is in `st` with a gain that covers his place.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X)

section
variable {st : XLayer} {K goal : Nat}

theorem set_parts (v : verifiedX st goal K = true) :
    (layersX st goal K)[0]! = st ∧ (∀ i, i < K → layerOkX goal (K - i - 1) (layersX st goal K)[i]! (layersX st goal K)[i+1]! = true) ∧
      (layersX st goal K)[K]!.isEmpty = true := by
  unfold verifiedX at v
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  exact ⟨v.1.1, v.1.2, v.2⟩

theorem set_step (v : verifiedX st goal K = true) {i : Nat} (hi : i < K) {s : LX} {g : Nat}
    (hs : (s, g) ∈ (layersX st goal K)[i]!.toList) {t : LX} {d : Nat} (ht : (t, d) ∈ succAny s) :
    (∃ g', (t, g') ∈ (layersX st goal K)[i+1]!.toList ∧ g + d ≤ g') ∨ g + d + 640 * (K - i - 1) ≤ goal := by
  have hl := (set_parts v).2.1 i hi
  simp only [layerOkX] at hl
  rw [← Array.all_toList, List.all_eq_true] at hl
  have h := List.all_eq_true.1 (hl (s, g) hs) (t, d) ht
  simp only [stepOkX, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inr h
  · split at h
    · rename_i r hr
      exact .inl ⟨r, toMapX_mem hr, by simpa using h⟩
    · simp at h

/-- `i` frames after a state of `st`. -/
def FromSet (st : XLayer) (K goal p₀ a i : Nat) (x : X) (p : Nat) : Prop :=
  p ≤ p₀ + a + 640 * i ∧ ((i ≤ K ∧ ∃ g, (ofX x, g) ∈ (layersX st goal K)[i]!.toList ∧ p ≤ p₀ + g) ∨ p + 640 * K ≤ p₀ + 640 * i + goal)

theorem FromSet.start (v : verifiedX st goal K = true) {x : X} {p p₀ a g : Nat} (hx : (ofX x, g) ∈ st.toList) (hp : p ≤ p₀ + g) (ha : p ≤ p₀ + a) :
    FromSet st K goal p₀ a 0 x p :=
  ⟨by omega, .inl ⟨Nat.zero_le _, g, by rw [(set_parts v).1]; exact hx, hp⟩⟩

theorem FromSet.move (v : verifiedX st goal K = true) {i p p' p₀ a : Nat} {x x' : X} (h : FromSet st K goal p₀ a i x p) (f : Paced x p x' p') :
    FromSet st K goal p₀ a (i + 1) x' p' := by
  obtain ⟨d, hd, hp, d640⟩ := f.succ
  obtain ⟨far, h⟩ := h
  refine ⟨by omega, ?_⟩
  rcases h with ⟨iK, g, hg, pg⟩ | h
  · have hi : i < K := by
      rcases Nat.lt_or_eq_of_le iK with h | h
      · exact h
      · have e := (set_parts v).2.2
        simp only [Array.isEmpty_iff] at e
        rw [h, e] at hg
        simp at hg
    rcases set_step v hi hg hd with ⟨g', hg', le⟩ | le
    · exact .inl ⟨hi, g', hg', by omega⟩
    · exact .inr (by omega)
  · exact .inr (by omega)

theorem FromSet.short {i p p₀ a q : Nat} {x : X} (h : FromSet st K goal p₀ a i x p) (h1 : p₀ + a + 640 * K < q)
    (h2 : p₀ + 640 * i + goal < q + 640 * K) : p < q := by
  obtain ⟨far, ⟨iK, _⟩ | h⟩ := h <;> omega

/-- `from_rest` for a start set: a run counted from frame `n₀` stays short of pixel `lane` up to frame `N`. -/
theorem from_set (v : verifiedX st goal K = true) {p₀ a n₀ N lane : Nat} (h1 : p₀ + a + 640 * K < lane * 256)
    (h2 : p₀ + 640 * (N - n₀) + goal < lane * 256 + 640 * K) (slow : p₀ + a ≤ 40 * 256 + 640 * n₀) :
    Runner lane N fun n x p => n₀ ≤ n ∧ FromSet st K goal p₀ a (n - n₀) x p where
  move {n x p x' p'} _ h f := ⟨by omega, by rw [show n + 1 - n₀ = n - n₀ + 1 by omega]; exact h.2.move v f⟩
  short hn h := h.2.short h1 (by omega)
  slow h := by have := h.2.1; omega

/-- From one frame of `FromRest` to the start set of the frames behind it, if that frame gained at most `cap`. -/
theorem FromRest.capped {K₀ goal₀ cap : Nat} {p₀ p : Nat} {x : X} (first : firstIn starts366 goal₀ K₀ cap st = true) (v : verifiedX st goal K = true)
    (h : FromRest K₀ goal₀ p₀ 1 x p) (hp : p ≤ p₀ + cap) (near : p₀ + 640 + goal₀ < p + 640 * K₀) : FromSet st K goal p₀ cap 0 x p := by
  obtain ⟨_, ⟨_, g, hg, pg⟩ | h⟩ := h
  · have a := List.all_eq_true.1 first _ hg
    obtain ⟨⟨s, g'⟩, hs, e⟩ := List.any_eq_true.1 a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨rfl, le⟩ := e
    exact .start v hs (by omega) hp
  · omega
end

#print axioms from_set
end Smb.Level.Play
