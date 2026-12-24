import Smb.Level.Surface.PerchHeights
import Smb.Level.Play.HurtRead

/-!
# A hurt Mario's heights: the hit

He was in normal control at the enemies (`q`: `Rove`, `Aloft`, `Arc`, `Pulled`), and `Injured q r'` says what the hit changes: `$1D` is 1 now, and his height, speed and place are as they were. If he stood on the
floor he is `Stuck`.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Sim Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon
open Smb.Level.Surface.Falling (Aloft)
open Smb.Level.Surface.Arcs (Arc)
open Smb.Level.Surface.Steer (Rove Pulled)
open Smb.Level.Play.Hurt (Injured)

variable {n : Nat} {r' q : Ram}

private theorem vert_in : ∀ i ∈ Falling.vert, i ∈ Play.Hurt.kept := by decide
private theorem path_in : ∀ i ∈ ([0x6D, 0x86, 0x400, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16), i ∈ Play.Hurt.kept := by decide

/-- **The tick that hits him.** `q`: he was in normal control at the enemies. -/
theorem Poise.hit (h : Injured q r') (a : Aloft q) (v : Rove q) (A : Arc n q) (p : Pulled q) (S : Swift q) (w : Low q) : Poise 0 n r' := by
  have b : r' 0xB5 = q 0xB5 := h.same _ (by decide)
  have e : airOf r' = airOf q := airOf_congr fun i hi => h.same i (vert_in i (by revert i; decide))
  have s : r' 0x1D ≠ 0 := by rw [h.state]; decide
  have V (i : UInt16) (hi : i ∈ Falling.vert) := h.same i (vert_in i hi)
  have t : tall r' = tall q := tall_congr fun i hi => V i (by revert i; decide)
  have d : Arcs.drop r' = Arcs.drop q := by unfold Arcs.drop; rw [t]
  have f : Arcs.fast r' = Arcs.fast q := Arcs.fast_same (V _ (by decide)) (V _ (by decide))
  have pl : placeR r' = placeR q := by unfold placeR; rw [h.same _ (path_in 0x6D (by decide)), h.same _ (path_in 0x86 (by decide)), h.same _ (path_in 0x400 (by decide))]
  have L : Lifted r' := fun one up => by
    have st : q 0x1D ≠ 0 := fun z => by
      have w := up.2.1
      rw [e, (a.row z).2] at w; exact absurd w (by decide)
    rw [e, pl]
    exact v.lifted (b.symm.trans one) ⟨st, by rw [← e]; exact up.2⟩
  refine ⟨a.kept V (.inr (.inl h.state)), ⟨fun one => ?_, by rw [b]; exact v.page, .inr (Lifted.by0 L), by rw [h.speeds]; exact v.sane⟩,
    ⟨⟨?_, by rw [V 0x9F (by decide)]; exact A.high.speed, fun z => absurd z s, by rw [t, V 0x9F (by decide), V 0x433 (by decide)]; exact A.high.climb⟩, by rw [V 0x70A (by decide)]; exact A.pull,
      fun far => ⟨fun z => absurd z s, ?_⟩⟩, p.same (V _ (by decide)) (V _ (by decide)), S.same fun i hi => V i (by revert i; decide), w.same d f (V _ (by decide)) (V _ (by decide))⟩
  · have g := v.grounded (b.symm.trans one)
    by_cases z : q 0x1D = 0
    · by_cases y : (airOf q).p < 0xB000
      · exact .inl ⟨fun _ => by rw [e]; exact y, fun k => absurd k s⟩
      · exact .inr (.inl ⟨s, by rw [e]; exact UInt16.not_lt.1 y, by rw [e]; exact g.floor z, by rw [e]; exact (a.row z).2⟩)
    · exact .inl ⟨fun _ => by rw [e]; exact g.air z, fun k => absurd k s⟩
  · rw [V 0x70A (by decide), V 0x709 (by decide), V 0x9F (by decide), V 0x433 (by decide)]; exact A.high.pull
  · rw [pl] at far
    rcases (A.rest far).2 with B | ⟨k, m, B, l⟩
    · exact .inl (B.congr d f)
    · exact .inr ⟨k, m, B.congr d (Int.le_of_eq f.symm) (V _ (by decide)) (V _ (by decide)), by rw [pl]; exact l⟩

#print axioms Poise.hit
end Smb.Level.Surface.Perched
