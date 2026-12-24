import Smb.Level.Surface.UnitHit
import Smb.Level.Surface.UnitTrailTime
import Smb.Level.Surface.UnitTrail

/-!
# Where the pole's own block pushes him

`post_place`: left of pixel 3165 the collision by the pole (`collided`) pushes him only from pixel 3155 on, and to the right only if `$45` is not 1, that is if he has no speed to the right.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Routine Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
set_option maxRecDepth 12000

set_option maxHeartbeats 4000000 in
theorem post_x {x y v vy md hd sd : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x5D) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB4) (box : (hd = 4 ∧ sd = 8) ∨ (hd = 0x12 ∧ sd = 0x18)) (dn : 0xB0 ≤ y → vy < 0x80) :
    poleX x y v vy md hd sd = x ∨ 0x53 ≤ x ∧ (poleX x y v vy md hd sd = x - 1 ∨ poleX x y v vy md hd sd = x + 1 ∧ md ≠ 1) := by
  unfold poleX polePush poleWall poleSide poleY poleStops poleLands poleSolid poleHead poleBump poleFoot tileAt poleMap cellAt upperHit climbable climbExt
  simp only [bne] at *
  bv_decide

/-- **What a wall between the stairs and the pole can do**: nothing; or it is the pole's own block, from pixel 3155 on, and to the right only if he does not go to the right (`$45`). -/
def Walled (q r' : Ram) : Prop := placeR r' = placeR q ∨ 807680 ≤ placeR q ∧ (placeR r' = placeR q - 256 ∨ placeR r' = placeR q + 256 ∧ r' 0x45 ≠ 1)

theorem post_place {q : Ram} (s : Site q) (d : Soft4 q) (hi : placeR q < 3165 * 256) : Walled q (collided q) ∧ ∀ i ∈ ([0x45, 0x700, 0x400] : List UInt16), collided q i = q i := by
  have other : ∀ i ∈ ([0x45, 0x700, 0x400] : List UInt16), collided q i = q i := by
    intro i hi
    exact collided_other q (by revert i; decide) (by revert i; decide) (by revert i; decide)
  refine ⟨?_, other⟩
  unfold Walled
  rcases near_of s d with h | h
  · obtain ⟨hd, sd, box, b⟩ := h.behind
    have n := x_next s.x1 s.x2
    have pg : (q 0x6D).toNat = 12 := by rw [s.page]; rfl
    have f4 := (q 0x400).toNat_lt
    have x2 : q 0x86 < 0x5D := UInt8.lt_iff_toNat_lt.2 (by show _ < 93; unfold placeR at hi; omega)
    have k := post_x (v := q 0x57) (md := q 0x45) s.x1 x2 h.y1 h.y2 box h.dn
    have x53 (h : 0x53 ≤ q 0x86) : 807680 ≤ placeR q := by
      have := UInt8.le_iff_toNat_le.1 h
      simp only [show (0x53 : UInt8).toNat = 83 from rfl] at this
      unfold placeR; omega
    have e : placeR (collided q) = (((q 0x6D).toNat * 65536 + (poleX (q 0x86) (q 0xCE) (q 0x57) (q 0x9F) (q 0x45) hd sd).toNat * 256 + (q 0x400).toNat : Nat) : Int) := by
      unfold placeR; rw [b.page, s.page, b.keep 0x400 (by decide), b.x]
    rw [other 0x45 (by decide), e]
    rcases k with k | ⟨x, k | ⟨k, m⟩⟩ <;> rw [k]
    · exact .inl rfl
    · exact .inr ⟨x53 x, .inl (by unfold placeR; rw [n.2]; have := UInt8.le_iff_toNat_le.1 x; simp only [show (0x53 : UInt8).toNat = 83 from rfl] at this; omega)⟩
    · exact .inr ⟨x53 x, .inr ⟨by unfold placeR; rw [n.1]; omega, m⟩⟩
  · have e (i : UInt16) (h1 : i ≠ 0x490) (h2 : i ≠ 0x9F) (h3 : i ≠ 0x1D) := above_same h h1 h2 h3
    left; unfold placeR
    rw [e 0x6D (by decide) (by decide) (by decide), e 0x86 (by decide) (by decide) (by decide), e 0x400 (by decide) (by decide) (by decide)]
#print axioms post_place
end Smb.Level.Surface.Steer
