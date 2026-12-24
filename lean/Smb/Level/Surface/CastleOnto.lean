import Smb.Level.Surface.CastleGripStroll

/-!
# A low grab stays low

From `$CE` = `$A0` or more, which is where a low grab leaves him, he settles at `$A0`, and he comes off the pole on the block, with `$1D` = 0 (`Gripped.low`).
So the first movements behind the pole are on the ground, as `castle_125` asks.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem settled_low : ∀ p ∈ grips, 0xA0 ≤ p.2.2 → settled p.2.2 = 0xA0 ∧ released p.2.2 = 0 := by decide

section
attribute [local irreducible] poleMap last

/-- **A frame on the pole keeps a low grab low.** -/
theorem Gripped.low {r e : Ram} (k : Gripped r e) (y : 0xA0 ≤ r 0xCE) : 0xA0 ≤ e 0xCE ∧ (Dropped e → e 0x1D = 0 ∧ e 0xCE = 0xA0) := by
  have fin (h : e 0xCE = 0xA0) : 0xA0 ≤ e 0xCE ∧ (Dropped e → e 0x1D = 0 ∧ e 0xCE = 0xA0) := by
    refine ⟨by rw [h]; decide, fun d => ?_⟩
    rcases d.st with d | ⟨_, d | d⟩
    · exact d
    · rw [h] at d; exact absurd d (by decide)
    · rw [h] at d; exact absurd d (by decide)
  rcases k with k | ⟨a, b, k1, _, _, w, k4⟩
  · have e1 := k 0xCE (by decide)
    refine ⟨by rw [e1]; exact y, fun d => ?_⟩
    rcases d.st with d | ⟨_, d | d⟩
    · exact d
    · rw [e1] at d; rw [d] at y; exact absurd y (by decide)
    · rw [e1] at d; rw [d] at y; exact absurd y (by decide)
  refine fin ?_
  obtain ⟨z, hz, p, hp, ⟨_, _, h3⟩, mv⟩ := w.move
  have y' : 0xA0 ≤ p.2.2 := by rw [← h3, k1 0xCE (by decide) (by decide) (by decide)]; exact y
  obtain ⟨s1, _⟩ := settled_low p hp y'
  have at_ {z : UInt8 × UInt8} {st x f : UInt8} (post : ∀ d ∈ gripPost z st x f [settled p.2.2], d.2.mem (b d.1) = true) : e 0xCE = 0xA0 := by
    rw [k4 0xCE (by decide), ← s1]; simpa [VS.mem] using post (0xCE, .set [settled p.2.2]) (by simp [gripPost])
  rcases mv with ⟨_, _, post⟩ | ⟨_, post⟩
  · exact at_ post
  · have post : ∀ d ∈ nextPostTail z p, d.2.mem (b d.1) = true := fun d hd => post d (List.mem_cons_of_mem _ hd)
    unfold nextPostTail at post
    split at post
    · exact at_ post
    · exact at_ post
end

#print axioms Gripped.low
end Smb.Level.Surface.Home
