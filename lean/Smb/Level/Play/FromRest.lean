import Smb.Level.Play.Paced
import Smb.Level.Play.Phase

/-!
# From rest, `loss` behind 640 a frame

`FromRest`: `i` frames after a start at rest, at position `p₀` or less, facing right. The check `verifiedX` over `K` frames says that he has
then lost at least `640 K - goal` against 640 a frame, whatever is pressed. `Pace366` is the case `p₀` = pixel 40, `K` = 27, `goal` = 7295.
-/
namespace Smb.Level.Play
open Smb.Model.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X)

section
variable {K goal : Nat}

theorem rest_parts (v : verifiedX starts366 goal K = true) :
    (layersX starts366 goal K)[0]! = starts366 ∧
      (∀ i, i < K → layerOkX goal (K - i - 1) (layersX starts366 goal K)[i]! (layersX starts366 goal K)[i+1]! = true) ∧
      (layersX starts366 goal K)[K]!.isEmpty = true := by
  unfold verifiedX at v
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at v
  exact ⟨v.1.1, v.1.2, v.2⟩

theorem rest_step (v : verifiedX starts366 goal K = true) {i : Nat} (hi : i < K) {s : LX} {g : Nat}
    (hs : (s, g) ∈ (layersX starts366 goal K)[i]!.toList) {t : LX} {d : Nat} (ht : (t, d) ∈ succAny s) :
    (∃ g', (t, g') ∈ (layersX starts366 goal K)[i+1]!.toList ∧ g + d ≤ g') ∨ g + d + 640 * (K - i - 1) ≤ goal := by
  have hl := (rest_parts v).2.1 i hi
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

/-- `i` frames after a start at rest at `p₀` or less. -/
def FromRest (K goal p₀ i : Nat) (x : X) (p : Nat) : Prop :=
  p ≤ p₀ + 640 * i ∧ ((i ≤ K ∧ ∃ g, (ofX x, g) ∈ (layersX starts366 goal K)[i]!.toList ∧ p ≤ p₀ + g) ∨ p + 640 * K ≤ p₀ + 640 * i + goal)

theorem FromRest.start (v : verifiedX starts366 goal K = true) {x : X} {p p₀ : Nat} (hx : x = ⟨0, 0, 1, 0, 0, 0⟩) (hp : p ≤ p₀) :
    FromRest K goal p₀ 0 x p := by
  refine ⟨by omega, .inl ⟨Nat.zero_le _, 0, ?_, by omega⟩⟩
  rw [(rest_parts v).1, hx]
  exact List.mem_singleton.2 rfl

theorem FromRest.move (v : verifiedX starts366 goal K = true) {i p p' p₀ : Nat} {x x' : X} (h : FromRest K goal p₀ i x p) (f : Paced x p x' p') :
    FromRest K goal p₀ (i + 1) x' p' := by
  obtain ⟨d, hd, hp, d640⟩ := f.succ
  obtain ⟨far, h⟩ := h
  refine ⟨by omega, ?_⟩
  rcases h with ⟨iK, g, hg, pg⟩ | h
  · have hi : i < K := by
      rcases Nat.lt_or_eq_of_le iK with h | h
      · exact h
      · have e := (rest_parts v).2.2
        simp only [Array.isEmpty_iff] at e
        rw [h, e] at hg
        simp at hg
    rcases rest_step v hi hg hd with ⟨g', hg', le⟩ | le
    · exact .inl ⟨hi, g', hg', by omega⟩
    · exact .inr (by omega)
  · exact .inr (by omega)

theorem FromRest.short {i p p₀ lane : Nat} {x : X} (h : FromRest K goal p₀ i x p) (h1 : p₀ + 640 * K < lane * 256)
    (h2 : p₀ + 640 * i + goal < lane * 256 + 640 * K) : p < lane * 256 := by
  obtain ⟨far, ⟨iK, _⟩ | h⟩ := h <;> omega

/-- **A start at rest further in**, as a run counted from frame `n₀`: he stays short of pixel `lane` up to frame `N`. -/
theorem from_rest (v : verifiedX starts366 goal K = true) {p₀ n₀ N lane : Nat} (h1 : p₀ + 640 * K < lane * 256)
    (h2 : p₀ + 640 * (N - n₀) + goal < lane * 256 + 640 * K) (slow : p₀ ≤ 40 * 256 + 640 * n₀) :
    Runner lane N fun n x p => n₀ ≤ n ∧ FromRest K goal p₀ (n - n₀) x p where
  move {n x p x' p'} _ h f := ⟨by omega, by rw [show n + 1 - n₀ = n - n₀ + 1 by omega]; exact h.2.move v f⟩
  short hn h := h.2.short h1 (by omega)
  slow h := by have := h.2.1; omega
end

#print axioms from_rest
end Smb.Level.Play
