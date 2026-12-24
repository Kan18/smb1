import Smb.Level.Surface.PoleCovered

/-!
# The collision makes a frame of `Walks`

`walks`: his routine takes him from `c` to the state `r` at `$B15A` (`Treads`), at pixels 3136 to 3186 with the map of the flagpole's foot (`Site`). Then the state
behind the collision is a step of `Walks`. That he comes at most 4 pixels deep into the floor, and not on the way up, follows from the invariants of the path.
The rest of the frame is not in it.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play
open Smb.Bound.Opening33 (X stopped readX)

/-- The place, the map and the cells the collision asks for, at any height. -/
structure Site (r : Ram) : Prop where
  low : Base r
  high : Shaft r
  page : r 0x6D = 0x0C
  x1 : 0x40 ≤ r 0x86
  x3 : r 0x86 < 0x73
  spring : r 0x70E = 0
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  screen : r 0xB5 = 1
  live : r 0x716 = 0
  engine : r 0x0E = 8

/-- As the theorems of the pole's foot ask for it. -/
theorem Site.x2 {r : Ram} (h : Site r) : r 0x86 < 0x80 := UInt8.lt_trans h.x3 (by decide)

/-- On the floor or in it he is not on the way up. -/
theorem floor_down {c : Foot} (inv : Round.Inv c) (l : Level c) {y : X} {m : Int} {b : AirS} (mv : Round.Treads c y m b) (h : 0xB000 ≤ b.p) : b.w < 0x8000 := by
  cases mv with
  | ground _ s _ =>
    rcases inv.2 with k | ⟨t, is, _⟩
    · exact (u16_absurd (u16_a5b k) h).elim
    · cases t with
      | floor => exact is.2.2.2
      | falls => exact absurd s is.1
      | f1 => exact absurd s is.1
      | f2 => exact absurd s is.1
      | s1 => exact absurd s is.1
      | s2 => exact absurd s is.1
  | jump _ _ s _ p5 _ =>
    exfalso
    rcases u16_split c.air.p 0xA500 with k | k
    · exact u16_absurd (u16_a5b (leap_up p5 k c.x.xa)) h
    · have fl := l.deep.elim (fun z => (row_a5 (l.row s) k z).elim) (·.2)
      have := leap_floor fl.1 fl.2 c.x.xa
      split at this
      · rw [this] at h; exact u16_absurd heights.1.2.1 h
      · exact u16_absurd (heights.2.2 _ this).1.2.1 h
  | flight _ _ s _ hi slow _ way =>
    by_cases d : c.air.w < 0x8000
    · exact (down_way way hi (slow d)).2
    · exact (u16_absurd (u16_le_lt (up_way way hi d) (l.deep.resolve_right fun z => s z.1)) h).elim

theorem cat_b5 (y s : UInt8) (h : cat y s < 0xB500) : y ≤ 0xB4 := by unfold cat at h; bv_decide

/-- **The collision of every step** at the foot of the pole. -/
theorem walks {c : Foot} {r : Ram} {y : X} (inv : Round.Inv c ∧ Level c) (s : Site r) (hx : readX r = stopped y y.v)
    (mv : Round.Treads c y (placeR r) (airOf r)) : Round.Walks c (footOf (collided r)) := by
  rcases u8_split (r 0xCE) 0xA0 with h | h
  · obtain ⟨a, b, d⟩ := collides_above ⟨s.high, s.page, s.x1, s.x3, h, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩ hx c
    exact .step mv a b d
  · have deep : r 0xCE ≤ 0xB4 := cat_b5 _ _ (inv.2.moved mv.moved).2.1
    have dn : 0xB0 ≤ r 0xCE → r 0x9F < 0x80 := fun k => by
      have := floor_down inv.1 inv.2 mv (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact k)
      rw [← (cat_lt (r 0x9F) (r 0x433)).2.2.2]; exact this
    obtain ⟨a, b, d⟩ := collides ⟨s.low, s.page, s.x1, s.x2, h, deep, dn, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩ hx c
    exact .step mv a b d

#print axioms walks
end Smb.Level.Surface
