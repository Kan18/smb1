import Smb.Level.Play.FromHop
import Smb.Exec.LaunchHopOk

/-!
# From the exit pipe, with 14 runs of air behind a jump

`Hop n x a p`: his place in frame `n`, counted as in `Still`, with the counter `a` of the frames of air still certain. He comes out at rest at pixel 2616 on a pipe of
the pixels 2608 to 2639; the first frame gains at most 16/256 of a pixel, a jump gives 14 runs of his routine with `$1D ≠ 0`, and he steps off the pipe without one at
pixel 2637 or more, or at its left end. At frame 1262 he is then below place 807088 (`Hop.place`), 80/256 of a pixel less than `Still.place` says. That the game's
frames are of this kind (`Hopped`) is not shown here.
-/
namespace Smb.Level.Surface.Unit
open Smb.Level.Play Smb.Exec.Launch
open Smb.Bound.Opening33 (X)

/-- His place in frame `n`, for a start that counts as frame 1031 and no push in the first frame, `a` frames of air being certain. -/
def Hop (n : Nat) (x : X) (a p : Nat) : Prop := 1032 ≤ n ∧ FromHop pipeHop (2616 * 256) 16 (n - 1032) x a p

/-- Where he may be in the air at the end of frame `n` without a jump: from pixel 2637 on, or before pixel 2596. -/
def OffPipe (p : Nat) : Prop := 2637 * 256 ≤ p ∨ p < 2596 * 256

variable {n a a' p p' : Nat} {x x' : X}

/-- The first frame, from rest on the pipe. -/
theorem Hop.first (h : Hopped 13 False x 0 p x' a' p') (hx : x = ⟨0, 0, 1, 0, 0, 0⟩) (hp : p ≤ 2616 * 256) (near : p' ≤ 2616 * 256 + 16) : Hop 1032 x' a' p' :=
  ⟨Nat.le_refl _, .first (x := x) (a := 0) hop_ok (by subst hx; exact hop_first) (h.mono False.elim) hp near⟩

/-- **One frame.** `far`: he goes left by no more than 640 a frame. -/
theorem Hop.move (h : Hop n x a p) (f : Hopped 13 (OffPipe p') x a p x' a' p') (far : 2616 * 256 ≤ p' + 16 + 640 * (n + 1 - 1032)) : Hop (n + 1) x' a' p' := by
  refine ⟨by have := h.1; omega, ?_⟩
  have e : n + 1 - 1032 = n - 1032 + 1 := by have := h.1; omega
  rw [e] at far ⊢
  exact h.2.move hop_ok (f.mono fun o => o.elim .inl fun o => .back (cap := 16) (back := 20 * 256) far (by omega) (by decide))

/-- **At frame 1262**, 230 behind the first, he is below place 807088. -/
theorem Hop.place (h : Hop 1262 x a p) : p < 807088 := h.2.short (by decide) (by decide)

#print axioms Hop.first
#print axioms Hop.move
#print axioms Hop.place
end Smb.Level.Surface.Unit
