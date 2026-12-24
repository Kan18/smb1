import Smb.Level.Surface.HitPast
import Smb.Level.Surface.FreshTick

/-!
# The tick that hits a Mario who has not jumped

`Blow.drift`: `Arcs.Drifting` at the state `t` in which he is injured (`Hitting`), for `Common.Raised.hit`. A movement and a collision as in `Arcs.drift_step`, without a stomp and left of pixel 3009.5. What stops his rise there, a brick
or a block, sends him on his way as `Origin.shoved`: he is in a goomba's reach, so he is that far back.
-/

/-- Pixel 2870, as in `FreshStep`. -/
local notation "hills" => (734720 : Int)
/-- Pixel 3009.5, as in `HitBlow`. -/
local notation "poleFrom" => (770432 : Int)

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided)
open Smb.Level.Surface.Skies (High)
open Smb.Level.Surface.Arcs

variable {r r' s t : Ram} {c : Plan.Core} {n : Nat}

/-- **He has not jumped, and is hit.** -/
theorem Blow.drift (x : Strides r s c) (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (left : placeR r < poleFrom) (B : Blow n c.p.ram r') (K : High r) (P : Pulled r)
    (D : Fresh r → Drifting n r) (k : Hitting (n + 1) t r') (F1 : Fresh t) : Drifting (n + 1) t := by
  obtain ⟨e, C, _, _, e8, I⟩ := B.hit
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  have sm := x.steered.same
  obtain ⟨R, _⟩ := rises_wide x f m r8 K
  have page := f.low_page m sm r8 x.moved
  have b : Bends c.p.ram e := collided_bends C e8
  obtain ⟨_, pu⟩ := aside_by1 (Collided.beside C e8).2 (by omega) (by omega)
  have ga : placeR e ≤ placeR r + 640 ∨ placeR e < 256 * (placeR r / 256 + 3) := rim_slide (f.gain m z x.steered x.moved pu)
  -- `t`, `r'` and `e` have the same place, height and speed
  have V (i : UInt16) (hi : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400] : List UInt16)) : t i = e i ∧ t i = r' i := by
    have j : i ∈ Play.Hurt.kept := by revert i; decide
    exact ⟨(k.hit.same i j).symm.trans (I.same i j), (k.hit.same i j).symm⟩
  have pe : placeR t = placeR e := by unfold placeR; rw [(V 0x6D (by decide)).1, (V 0x86 (by decide)).1, (V 0x400 (by decide)).1]
  have te : drop t = drop e := drop_same fun i hi => (V i (by revert i; decide)).1
  have fe : Arcs.fast t = Arcs.fast e := fast_same (V _ (by decide)).1 (V _ (by decide)).1
  have gr : c.p.ram 0x709 = t 0x709 ∧ c.p.ram 0x70A = t 0x70A := ⟨by rw [(V _ (by decide)).1, b.kept.2.2.1], by rw [(V _ (by decide)).1, b.kept.2.2.2]⟩
  -- he had not jumped before
  have pq : Pulls s c.p.ram := go_pulls ⟨f.air sm, by rw [sm _ (by decide)]; exact f.state⟩ (by rw [sm _ (by decide), r8]; decide) ((sm _ (by decide)).trans z) (sm.dry (mem_dry m).1)
    ⟨x.moved.same, sm.dry (mem_dry m).1, fun _ => x.moved.agree⟩
  have D := D (P.resolve_left fun j => fresh_not_jumped F1 ((pq.jumped (j.same (sm _ (by decide)) (sm _ (by decide)))).same gr.1.symm gr.2.symm))
  obtain ⟨q_slow, q_quick⟩ := D.speeds R (gr.2.trans F1.1)
  obtain ⟨pg, pd⟩ := fresh_pull F1 k.arc.high
  -- his rise goes on, or is stopped on the screen
  have how : (drop t = drop c.p.ram ∧ Arcs.fast t = Arcs.fast c.p.ram) ∨ (-512 ≤ Arcs.fast t ∧ (hills ≤ placeR r → 0x3000 ≤ drop t)) := by
    rcases b.how with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
    · refine .inl ⟨te.trans (drop_same fun i hi => ?_), fe.trans (fast_same h2 h3)⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact b.kept.1
      · exact h1
      · exact b.kept.2.1
    · by_cases L : Lofty c.p.ram
      · have F (i : UInt16) (hi : i ∈ floatL) (j : i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400] : List UInt16)) : t i = c.p.ram i := (V i j).2.trans (B.still L i hi)
        exact .inl ⟨drop_same fun i hi => F i (by revert i; decide) (by revert i; decide), fast_same (F _ (by decide) (by decide)) (F _ (by decide) (by decide))⟩
      · have w := fast_up (q := e) h2 (by decide)
        rw [show (0xFE : UInt8).toNat = 254 from rfl] at w
        refine .inr ⟨by omega, fun far => ?_⟩
        have one : c.p.ram 0xB5 = 1 := (byte_two page).resolve_left fun k => L (.inl k)
        rw [te]
        exact (bends_height b one).2.1 (UInt8.not_lt.1 fun y => L (.inr ⟨one, y, by omega, by omega⟩))
  refine ⟨by rcases how with h | h <;> omega, fun u => ?_, fun far => ?_⟩
  · rcases how with ⟨h1, h2⟩ | h
    · exact (q_quick (by omega)).imp fun _ h => Arcs.above_same rfl rfl h h1 h2 pg pd
    · omega
  by_cases st : t 0x1D = 0
  · exact .inl ⟨st, .inl ⟨by have := pu.most; omega, ((k.arc.rest far).1 st).1⟩⟩
  refine .inr ⟨st, ?_⟩
  by_cases far0 : hills ≤ placeR r
  rotate_left
  · exact Drifts.any k.arc.high (by rcases how with h | h <;> omega) pg pd (by omega)
  rcases how with ⟨h1, h2⟩ | ⟨w, h⟩
  · have W : Arcing n c.p.ram (placeR t) := D.arcing R (gr.2.trans F1.1) far0 (by rw [pe]; exact ga)
    exact (W.keep k.rove pg pd st h1 (Int.le_of_eq h2.symm)).2
  · refine ⟨.shoved, 0, ⟨h far0, by show (-720 : Int) ≤ _; omega, fun u => by have := pg u; show (0x28 : Int) ≤ _; omega, by show (0x28 : Int) ≤ _; omega⟩, ?_⟩
    have := k.early; have := (t 0x400).toNat_lt
    rw [px_place]; simp only [Origin.reach]; omega

#print axioms Blow.drift
end Smb.Level.Surface.Steer
