import Smb.Level.Surface.SeeWalkHead
import Smb.Level.Surface.SeeWalkTail
import Smb.Level.Surface.SeeNearHead
import Smb.Level.Surface.SeeNearTail
import Smb.Level.Surface.WideRight
import Smb.Level.Surface.SkyCarry
import Smb.Level.Surface.EightFit
import Smb.Level.Surface.FlatCarry
import Smb.Level.Surface.WideFooting

/-!
# His place on the screen on the way to the pole, and at the node

`Stage.see_move`: `SeeMove` for both stages of the surface. `right_carry`: from the exit pipe to the node he is at most 174 pixels right of the screen's left edge, 112 and the 58 1/2 that
he may have lost and one for the pixel's fraction; so `Inside` is carried without a premise (`inside_whole`). `Screened.node`: from pixel 3132.5 on he is at least 39 pixels right of the edge;
`Screened.room` is `Room8 0`.
-/
namespace Smb.Level.Surface.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride Smb.Level Smb.Level.Surface
open Smb.Bound.Opening33 (X)
open Smb.Bound.SpeedLink (HC hc pos16)
open Smb.Level.Room (Risen)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Steer (Room8)
open Smb.Level.Surface.Soon

theorem walk_see_checks : Area.SeeChecks walkKit := ⟨walk_seeCool, walk_seeHole, walk_seeRel, walk_seeSee, walk_seeKeeps, walk_seeStart, walk_seeGate, walk_seeHead, walk_seeTail⟩
theorem near_see_checks : Area.SeeChecks nearKit := ⟨near_seeCool, near_seeHole, near_seeRel, near_seeSee, near_seeKeeps, near_seeStart, near_seeGate, near_seeHead, near_seeTail⟩

theorem Stage.see_move {F : Nat → X → Nat → Prop} {N n m : Nat} {c c' : Plan.Core} (R : Runner 3155 N F) (hn : n < N) (hN : N ≤ 1302) (h : Stage F n c)
    (u : Unjolted F n c.p.ram) (z6 : c.p.ram 0x756 = 0) (zE : c.p.ram 0x79E = 0) (t : Tick oneOne c m c') : SeeStill c.p.ram c'.p.ram ∨ SeeMove c.p.ram c'.p.ram := by
  rcases h with ⟨g, ld, le⟩ | g
  · have x := walk_see_checks.frame walk_checks R hn (c' := c') (m := m) g.entry u z6 zE (b := 3066) (l := 40 + 3 * n) ⟨fun _ => ld, fun _ => le, g.low, g.high⟩ (fun _ => by decide) (by omega)
    rw [walk_spec] at x
    exact x t
  · have x := near_see_checks.frame near_checks R hn (c' := c') (m := m) g.entry u z6 zE (b := 0) (l := 40 + 3 * n) ⟨fun i => i.elim, fun i => i.elim, g.low, g.high⟩ (fun i => i.elim) (by omega)
    rw [near_spec] at x
    exact x t

theorem Known.sees {k q : Nat} {c c' : Plan.Core} (hk : k < 231) (K : Known k q c) (zE : c.p.ram 0x79E = 0) (t : Tick oneOne c 1 c') : SeeStill c.p.ram c'.p.ram ∨ SeeMove c.p.ram c'.p.ram := by
  rcases K.stage.phase_of.unjolted K.does with u | u
  · exact Stage.see_move approaching (show 1031 + k < 1262 by omega) (by decide) K.stage u K.small zE t
  · have s : Stage Behind58 (1031 + k) c := K.stage.swap fun _ _ => u.run _ (.inl rfl)
    exact Stage.see_move (behind58 (N := 1262) (by decide)) (show 1031 + k < 1262 by omega) (by decide) s u K.small zE t

/-- The two bounds, from pixel 2616 on and with the screen at 2560, and what the scroll handler reads. -/
structure Screened (k q : Nat) (c : Plan.Core) : Prop where
  left : Left k q c
  far : Far (2616 * 256) k c.p.ram
  edge : Near80 (2616 * 256) 2560 k c.p.ram
  seen : c.p.ram 0x755 = c.p.ram 0x86 - c.p.ram 0x71C
  calm : c.p.ram 0x79E = 0
  lock : c.p.ram 0xB5 ≤ 1 → c.p.ram 0x723 = 0
  wide : gap c.p.ram ≤ 240
  world : (hc c.p.ram).L < 0xFF03

variable {k q : Nat} {c c' : Plan.Core}

theorem Screened.right (h : Screened k q c) : gap c.p.ram ≤ 177 := by
  have n := h.left.near; have := h.left.count
  have p := place_gap h.wide h.world
  rcases h.far with ⟨_, f⟩ | ⟨m, hm, _, f, _⟩
  · omega
  · rcases m with _ | m
    · have : gain 0 = 0 := rfl
      omega
    · have := (gain_step m (by omega)).2.2; omega

/-- **From pixel 3132.5 on he is at least 39 pixels from the screen's left edge**: the screen has moved, and it last moved when he was 80 pixels from its edge. -/
theorem Screened.node (h : Screened k q c) (there : 801920 ≤ placeR c.p.ram) : 39 ≤ gap c.p.ram := by
  have n := h.left.near; have := h.left.count
  have p := place_gap h.wide h.world
  have := h.right
  have := slack_le (c.p.ram 0x57)
  rcases h.edge.edge with e | e
  · omega
  · unfold lean at e; omega

/-- `Room8 0` at the node. -/
theorem Screened.room (h : Screened k q c) (there : 801920 ≤ placeR c.p.ram) (high : High c.p.ram) : Room8 0 c.p.ram :=
  ⟨by have := h.node there; unfold gap at this; omega, by have := h.right; unfold gap at this; omega, room_top high 0⟩

theorem lock_step {r r' : Ram} (b : r 0xB5 ≤ 1) (z : r 0xB5 ≤ 1 → r 0x723 = 0) (e : r' 0x723 = r 0x723 ∨ r' 0x723 = 1 ∧ 2 ≤ r' 0xB5) : r' 0xB5 ≤ 1 → r' 0x723 = 0 := fun h =>
  e.elim (·.trans (z b)) fun g => absurd g.2 (by revert h; generalize r' 0xB5 = v; intro h; bv_decide)

open Smb.Bound.Sweep (eqByte) in
private theorem arrival_screened : ([(0x723, 0), (0x785, 0), (0x755, 56), (0x79E, 0)] : List (UInt16 × UInt8)).all (fun d => eqByte Smb.Bound.Sweep.Rise.arrival.g d.1 d.2) = true := by native_decide

theorem Screened.start (hq : 1015 ≤ q) (h : Risen c) : Screened 0 q c := by
  have w {a : UInt16} {v : UInt8} (m : (a, v) ∈ ([(0x723, 0), (0x785, 0), (0x755, 56), (0x79E, 0)] : List (UInt16 × UInt8))) : c.p.ram a = v :=
    h.fits.byte (List.all_eq_true.1 arrival_screened (a, v) m)
  have e : gap c.p.ram = 56 := by
    simp only [gap, HC.D, HC.L, HC.P, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide),
      h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide)]
    decide
  have l : (hc c.p.ram).L = 2560 := by
    simp only [HC.L, hc, h.cells (a := 0x71A) (v := 0x0A) (by decide), h.cells (a := 0x71C) (v := 0) (by decide)]; decide
  have p : placeR c.p.ram = 2616 * 256 := by
    unfold placeR
    rw [h.cells (a := 0x6D) (v := 0x0A) (by decide), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x400) (v := 0) (by decide)]
    decide
  exact ⟨left_carry.start hq h, .inl ⟨w (by simp), by rw [e, p]; decide⟩, ⟨.inl (by rw [l]; rfl), by rw [p]; decide⟩,
    by rw [w (a := 0x755) (v := 56) (by simp), h.cells (a := 0x86) (v := 0x38) (by decide), h.cells (a := 0x71C) (v := 0) (by decide)]; decide,
    w (by simp), fun _ => w (by simp), by rw [e]; decide, by rw [l]; decide⟩

/-- **From the exit pipe to the node he is at most 174 pixels right of the screen's left edge.** -/
theorem right_carry : Carry Screened fun r => gap r ≤ 177 where
  start hq h := .start hq h
  stay {k q c c'} hk K Z t h9 e8 z6 near := by
    have left := left_carry.stay hk K Z.left t h9 e8 z6 near
    rcases K.sees hk Z.calm t with m | m
    · obtain ⟨f, e⟩ := far_still m Z.far Z.edge
      have own {a : UInt16} (ha : a ∈ mine) := m.still.drift.own a ha
      have eL : (hc c'.p.ram).L = (hc c.p.ram).L := by simp only [hc, HC.L, own (a := 0x71A) (by decide), own (a := 0x71C) (by decide)]
      exact ⟨left, f, e, by rw [m.seen, own (a := 0x86) (by decide), own (a := 0x71C) (by decide)]; exact Z.seen, m.calm.trans Z.calm,
        lock_step K.posed.footing.2 Z.lock (.inl m.lock), by rw [(drift_gap m.still.drift).1]; exact Z.wide, by rw [eL]; exact Z.world⟩
    · have := m.count; rw [h9] at this; exact (Smb.Level.Pipe.up_one rfl this).elim
  next {k q c c'} hk K Z t h9 e8 z6 near := by
    have left := left_carry.next hk K Z.left t h9 e8 z6 near
    rcases K.sees hk Z.calm t with m | m
    · have := m.still.count; exact (Smb.Level.Pipe.up_one this h9).elim
    · have w := (K.moves hk t).1
      have hale : Hale c.p.ram := (K.stage.phase_of.unjolted K.does).elim (·.hale) (·.hale)
      have size : c.p.ram 0x70B = 0 := (K.stage.phase_of.unjolted K.does).elim (·.size) (·.size)
      obtain ⟨f, e⟩ := far_step m.toSeeCore hale size K.does w K.posed.inside (Z.lock K.posed.footing.2) Z.seen Z.far Z.edge
      obtain ⟨_, _, g2, g3⟩ := move_lean m.one hale size K.does w K.posed.inside
      exact ⟨left, f, e, m.seen, m.calm, lock_step K.posed.footing.2 Z.lock m.lock, g2, g3⟩
  says := Screened.right

/-- **`Inside` is carried from the exit pipe**, with no premise left. -/
theorem inside_whole : Carry Screened Inside :=
  { right_carry with says := fun h => inside_of h.left.gap (Nat.le_trans h.right (by decide)) }

/-- What `footing_carry` asks. -/
theorem close_carry : Carry Screened fun r => gap r ≤ 224 := { right_carry with says := fun h => Nat.le_trans h.right (by decide) }

#print axioms Stage.see_move
#print axioms right_carry
#print axioms inside_whole
#print axioms Screened.room
end Smb.Level.Surface.Wide
