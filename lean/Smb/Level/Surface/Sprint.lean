import Smb.Level.Surface.Through

/-!
# A start of play further in

`Sprint p₀ n₀`: from `p₀` at frame `n₀` he makes at most 640 a frame. A start at the halfway page is frame 513 of 1246: from pixel 1320 it
takes 733 frames to the flagpole's lane.
-/
namespace Smb.Level.Surface
open Smb.Level.Play Stride
open Smb.Bound.Opening33 (X)

def Sprint (p₀ n₀ n : Nat) (_ : X) (p : Nat) : Prop := n₀ ≤ n ∧ p ≤ p₀ + 640 * (n - n₀)

theorem sprint {p₀ n₀ N : Nat} (short : p₀ + 640 * (N - n₀) < 3155 * 256) (slow : p₀ ≤ 40 * 256 + 640 * n₀) : Runner 3155 N (Sprint p₀ n₀) where
  move {n x p x' p'} _ h q := by
    obtain ⟨d, _, hp, hd⟩ := q.succ
    obtain ⟨a, h⟩ := h
    exact ⟨by omega, by omega⟩
  short hn h := by obtain ⟨a, h⟩ := h; omega
  slow h := by obtain ⟨a, h⟩ := h; omega

/-- From anywhere on pixel 1320. -/
theorem halfway : Runner 3155 1246 (Sprint (1320 * 256 + 255) 513) := sprint (by decide) (by decide)

#print axioms halfway
end Smb.Level.Surface
