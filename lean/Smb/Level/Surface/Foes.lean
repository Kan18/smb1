import Smb.Level.Play.Drift
import Smb.Level.Surface.Walk
import Smb.Level.Surface.Near
import Smb.Level.Room.Climb

/-!
# Where the enemies are behind the exit pipe

`Foes n r`: after `n` movements since the first control on the surface (`Risen`), every slot of the enemies is empty, or holds something that
can neither hurt nor bounce him (a power-up, the flagpole's flag, the star flag, a defeated goomba), or a live goomba at most n/2 pixels away from
pixels 2768 to 2792. The enemy list is at its end mark, so no new enemy comes. `Risen.foes` is the start, `Strolled.drift` what the joint
`$BF02` does to it, and `Foes.short` the use: up to n = 663 nothing live is at pixel 3124.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Room

/-- The power-up, the flagpole's flag and the star flag. -/
def harmless : List UInt8 := [0x2E, 0x30, 0x31]

/-- `k` is at most `n` half pixels away from where the last group was. The lower bound keeps a step to the left from wrapping round. -/
structure Strolled (n : Nat) (r : Ram) (k : Foe) : Prop where
  low : 256 * 2768 ≤ foeFine r k + 128 * n
  high : foeFine r k ≤ 256 * 2792 + 128 * n

/-- A live goomba: bits 5 to 7 of its state are clear, and it walks at half a pixel a frame (or is flat, and does not move). -/
structure Goomba (n : Nat) (r : Ram) (k : Foe) : Prop where
  kind : r k.kind = 6
  live : r k.state ≤ 4
  speed : r k.speed = 8 ∨ r k.speed = 0xF8
  place : Strolled n r k

structure Foes (n : Nat) (r : Ram) : Prop where
  /-- The enemy list is at its end mark, and nothing waits in the frenzy buffer and its queue. -/
  data : r 0x739 = 29
  frenzy : r 0x6CB = 0 ∧ r 0x6CD = 0
  /-- Bit 5 of the state: defeated. The collision with Mario leaves at once then. -/
  slot : ∀ k : Foe, r k.on = 0 ∨ r k.kind ∈ harmless ∨ (r k.kind = 6 ∧ r k.state &&& 0xE0 = 0x20) ∨ Goomba n r k

/-! ## The start -/

theorem risen_foes : [(0x6CB, 0), (0x6CD, 0), (0xE9, 1), (0xEA, 0x9F), (0x1E, 0), (0x1F, 0), (0x401, 0), (0x402, 0)].all
    (fun q : UInt16 × UInt8 => (gAt Smb.Bound.Sweep.Rise.arrival.g q.1).sub (.set [q.2])) = true := by native_decide

theorem risen_cell {c : Plan.Core} (h : Risen c) {a : UInt16} {v : UInt8} (m : (a, v) ∈ [(0x6CB, 0), (0x6CD, 0), (0xE9, 1), (0xEA, 0x9F),
    (0x1E, 0), (0x1F, 0), (0x401, 0), ((0x402 : UInt16), (0 : UInt8))]) : c.p.ram a = v := by
  simpa [VS.mem] using VS.sub_sound (List.all_eq_true.1 risen_foes _ m) (h.fits.glob a)

/-- The enemy list of the surface is at `$9F01`, and byte 29 is its first `$FF`: nothing is left to read. -/
theorem list_end : (List.range 30).all (fun i => (Slice.rom (0x9F01 + i.toUInt16) == 0xFF) == (i == 29)) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.list {c : Plan.Core} (h : Risen c) : c.p.ram 0xE9 = 0x01 ∧ c.p.ram 0xEA = 0x9F ∧ c.p.ram 0x739 = 29 :=
  ⟨risen_cell h (by decide), risen_cell h (by decide), h.cells (by decide)⟩

theorem _root_.Smb.Level.Room.Risen.foes {c : Plan.Core} (h : Risen c) : Foes 0 c.p.ram := by
  have six : ∀ k : Foe, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  refine ⟨h.cells (by decide), ⟨risen_cell h (by decide), risen_cell h (by decide)⟩, fun k => ?_⟩
  rcases six k with rfl | rfl | rfl | rfl | rfl | rfl
  · have e : foeFine c.p.ram 0 = 256 * 2768 := by
      show 256 * (256 * (c.p.ram 0x6E).toNat + (c.p.ram 0x87).toNat) + (c.p.ram 0x401).toNat = _
      rw [h.cells (a := 0x6E) (v := 0x0A) (by decide), h.cells (a := 0x87) (v := 0xD0) (by decide), risen_cell h (a := 0x401) (v := 0) (by decide)]; rfl
    refine .inr (.inr (.inr ⟨h.cells (a := 0x16) (by decide), ?_, .inr (h.cells (a := 0x58) (by decide)), by omega, by omega⟩))
    show c.p.ram 0x1E ≤ 4
    rw [risen_cell h (a := 0x1E) (v := 0) (by decide)]; decide
  · have e : foeFine c.p.ram 1 = 256 * 2792 := by
      show 256 * (256 * (c.p.ram 0x6F).toNat + (c.p.ram 0x88).toNat) + (c.p.ram 0x402).toNat = _
      rw [h.cells (a := 0x6F) (v := 0x0A) (by decide), h.cells (a := 0x88) (v := 0xE8) (by decide), risen_cell h (a := 0x402) (v := 0) (by decide)]; rfl
    refine .inr (.inr (.inr ⟨h.cells (a := 0x17) (by decide), ?_, .inr (h.cells (a := 0x59) (by decide)), by omega, by omega⟩))
    show c.p.ram 0x1F ≤ 4
    rw [risen_cell h (a := 0x1F) (v := 0) (by decide)]; decide
  all_goals exact .inl (h.cells (by decide))

/-! ## One movement -/

/-- One movement of slot `k` is half a pixel. The speed is the one at the call; `SteadM` adds 0 to it while bit 6 of the state is clear. -/
theorem Strolled.drift {n : Nat} {r r' : Ram} {k : Foe} (h : Strolled n r k) (hn : n ≤ 5000) (d : FoeMoved k r r') (v : r k.speed = 8 ∨ r k.speed = 0xF8) :
    Strolled (n + 1) r' k := by
  obtain ⟨a, b⟩ := h
  rcases v with v | v
  · have := d.right (by rw [v]; decide) (by rw [v]; show _ + 16 * 8 < _; omega)
    rw [v, show 16 * (8 : UInt8).toNat = 128 from rfl] at this
    exact ⟨by omega, by omega⟩
  · have := d.left (by rw [v]; decide) (by rw [v]; show 16 * (256 - 248) ≤ _; omega)
    rw [v, show 16 * (256 - (0xF8 : UInt8).toNat) = 128 from rfl] at this
    exact ⟨by omega, by omega⟩

theorem Goomba.drift {n : Nat} {r r' : Ram} {k : Foe} (h : Goomba n r k) (hn : n ≤ 5000) (d : FoeMoved k r r') : Goomba (n + 1) r' k := by
  obtain ⟨_, o⟩ := d.other
  obtain ⟨_, o2, o3, o4⟩ := o k
  exact ⟨o2.trans h.kind, by rw [o3]; exact h.live, by rw [o4]; exact h.speed, h.place.drift hn d h.speed⟩

/-- The movement of another slot leaves it alone. -/
theorem Goomba.other {n : Nat} {r r' : Ram} {j k : Foe} (h : Goomba n r j) (d : FoeMoved k r r') (e : j ≠ k) : Goomba n r' j := by
  obtain ⟨o1, o⟩ := d.other
  obtain ⟨_, o2, o3, o4⟩ := o j
  exact ⟨o2.trans h.kind, by rw [o3]; exact h.live, by rw [o4]; exact h.speed, by rw [o1 j e]; exact h.place.low, by rw [o1 j e]; exact h.place.high⟩

theorem Goomba.mono {n m : Nat} {r : Ram} {k : Foe} (h : Goomba n r k) (e : n ≤ m) : Goomba m r k :=
  ⟨h.kind, h.live, h.speed, by have := h.place.low; omega, by have := h.place.high; omega⟩

/-- **For 663 frames nothing that hurts or bounces gets to pixel 3124**, which a contact at pixel 3140 needs. -/
theorem Foes.short {n : Nat} {r : Ram} (h : Foes n r) (hn : n ≤ 663) (k : Foe) (on : r k.on ≠ 0) (bad : r k.kind ∉ harmless)
    (live : r k.state &&& 0x20 = 0) : foeSpot r k < 3124 := by
  rcases h.slot k with e | e | ⟨_, e⟩ | e
  · exact absurd e on
  · exact absurd e bad
  · exfalso; revert live e; generalize r k.state = s; intro e live; bv_decide
  · have := e.place.high; rw [foeSpot_fine]; omega

/-! ## The joint in the two areas of the surface -/

/-- The stack levels tried: `$F2` from `MoveNormalEnemy` with the speed on the stack, `$F5` from its jumps, and those around them. -/
def driftLevels : List UInt8 := [0xF0, 0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7]

theorem near_drift : near.driftOk frameHints driftLevels = true := by native_decide
theorem walk_drift : walk.driftOk frameHints driftLevels = true := by native_decide

theorem near_turn : near.turnOk frameHints = true := by native_decide
theorem walk_turn : walk.turnOk frameHints = true := by native_decide

/-- In a list of cuts, `turn 0, drift 0, turn 1, drift 1, ..., turn 5, drift 5`. -/
def slotCuts (A : Area) {h1 h2 : String} {ss : List UInt8} (d : A.driftOk h1 ss = true) (t : A.turnOk h2 = true) (m : Follow) : List (Joint A × Follow) :=
  foeSlots.flatMap fun k => [(turnJoint A t k, m), (driftJoint A d [k], m)]

def nearSlots : Follow → List (Joint near × Follow) := slotCuts near near_drift near_turn
def walkSlots : Follow → List (Joint walk × Follow) := slotCuts walk walk_drift walk_turn

#print axioms Smb.Level.Room.Risen.foes
#print axioms Smb.Level.Room.Risen.list
#print axioms list_end
#print axioms Goomba.drift
#print axioms Foes.short
#print axioms nearSlots
#print axioms walkSlots
end Smb.Level.Surface
