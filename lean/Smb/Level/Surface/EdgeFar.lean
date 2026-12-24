import Smb.Level.Surface.EdgeWay
import Smb.Level.Surface.RoverFar

/-!
# One tick left of pixel 3009.5, whatever his size, also at the screen's edges

`edge_tick` and `edge_near`: `far_tick` and `far_near` with `FitW` for `Fit8`, so for everybody on the screen. They end as `NextF` says, or as `Rims`: he was a pixel left of the screen (a wall
had pushed him there in the frame before), the edge took him along by a pixel and a wall pushed him by another. Then he may have gained up to 767 instead of 640.
`edge_near_on`: who is not left of the screen has `NextF`.

Nothing is asked of his place on the left: he is right of the screen's edge behind his movement, and the map has the screen at pixel 2560 or more.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Airy restRows Unsped Strike Lower)
open Smb.Level.Surface.Hits (After)
open Smb.Bound.SpeedLink (hc)
open Smb.Level.Surface.Falling (headRows brows soles)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

section
variable (x : Strides r s c) (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0)
include x f m z

/-- **Where he is behind the frame.** -/
theorem Strides.edge_place (hi : placeR r < 770432) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) (D : Drift e r') :
    placeR r ≤ placeR r' + 896 ∧ (placeR r' ≤ placeR r + 640 ∨ Rimmed r r') := by
  have mo := f.moved m z x.steered x.moved
  have lo := f.right_of m z x.steered x.moved
  have := f.low
  obtain ⟨a, b⟩ := aside_wide (Collided.beside C e8).2 (by omega) (by omega)
  have k : placeR r' = placeR e := place_drift D
  have pu : Pushes c.p.ram r' := by
    unfold Pushes
    rw [k, px_place, px_place, a]
    rcases b with b | b | ⟨b, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  refine ⟨?_, f.gain m z x.steered x.moved pu⟩
  have : placeR c.p.ram ≤ placeR e + 256 := by
    rw [px_place, px_place, a]; rcases b with b | b | ⟨b, _⟩ <;> omega
  omega

/-- **`Rove` behind the frame**, with or without a stomp. -/
theorem Strides.rove_edge (r8 : r 0x0E = 8) (V : Rove r) (hi : placeR r < 770432) (C : Collided c.p.ram e) (e8 : e 0x0E = 8)
    (S : Strike c.p.ram e) (U : Unsped c.p.ram e) (g8 : r' 0x0E = 8) (A : After e r') (D : Drift e r') : Rove r' := by
  have h := x.steered.same
  have V' := V.alike h.alike
  have short : placeR r' < 771072 := by
    rcases (x.edge_place f m z hi C e8 D).2 with g | g
    · omega
    · have g := g.2
      rw [px_place] at hi ⊢
      have := (r' 0x400).toNat_lt; omega
  have B := Collided.beside C e8
  have rest := after_rest A g8
  have ground := footing_of (fun i hi => rest i (by revert i; decide))
    (Strolls.grounded (f.sink m h r8 x.moved) (f.strolls m h r8) (f.air h) S x.eight.1 x.falls.state (by rw [e8]; decide) (f.ground h))
  have low : Lower c.p.ram r' := B.1.trans ⟨rest _ (by decide), rest _ (by decide), by rw [rest 0xCE (by decide)]; exact UInt8.le_refl _⟩
  have dr := Falling.Collided.drops C e8
  have stomp {v : UInt8} (S : Hits.Stomped v e r') : Stomps c.p.ram r' := by
    refine ⟨S.up, ⟨(S.rest _ (by decide)).trans dr.pull.1, (S.rest _ (by decide)).trans dr.pull.2⟩, ?_⟩
    rcases dr.speed with k | k | k
    · rw [← k]; exact S.down.1
    · have := S.down.1; rw [k] at this; exact absurd this (by decide)
    · exact UInt8.le_trans (by decide) k
  have rises : Unsped c.p.ram r' ∨ Stomps c.p.ram r' := by
    rcases A with o | p | S | ⟨S, _⟩
    · exact absurd g8 o.ne
    · refine .inl fun one lo up => ?_
      have v (i : UInt16) (hi : i ∈ (0x1D : UInt16) :: Falling.vert) := p i (by revert i; decide)
      have ae : airOf r' = airOf e := airOf_congr fun i hi => v i (by revert i; decide)
      rw [ae]
      refine U one lo ?_
      unfold Rising at up ⊢; rwa [ae, v 0x1D (by decide)] at up
    · exact .inr (stomp S)
    · exact .inr (stomp S)
  have v5 : r' 0x57 = c.p.ram 0x57 ∨ r' 0x57 = 0 := by
    rcases D.speed with k | k
    · rw [k]; exact aside_speed B.2
    · exact .inr k
  have sn := sane_kept (f.sane m h r8 x.moved V'.sane) v5 fun i hi => (D.own i (by revert i; decide)).trans (aside_five B.2 i hi)
  exact ⟨ground.1, ground.2, Strolls.lifted (f.sink m h r8 x.moved) (f.strolls m h r8) (f.air h) low rises (f.ground h) V'.lifted ground.1 short, sn, fun _ far => by omega⟩
end

/-! ## The frame -/

/-- He goes on, and the screen's edge and a wall have taken him along (`Rimmed`). -/
structure RovedRim (n : Nat) (r r' : Ram) : Prop where
  rove : Rove r'
  herd : Herd (n + 1) (n + 1) r'
  turn : r' 0x09 = r 0x09 + 1
  does : r' 0x0E = 8
  low : placeR r ≤ placeR r' + 896
  rim : Rimmed r r'

/-- **From the collision to the end of the frame.** -/
theorem Strides.edge (hn : n ≤ 5000) (x : Strides r s c) (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r)
    (over : Overhead c.p.ram) (soled : Soled c.p.ram) (hi : placeR r < 770432) : Thru late.spec V c (late.Ran (fun r r' => RovedF n r r' ∨ RovedRim n r r') r) := by
  have mo := f.moved m z x.steered x.moved
  let P : Ram → Ram → Prop := fun r r' => (RovedF n r r' ∨ RovedRim n r r') ∨ Herd (n + 1) (n + 1) r' ∧ (r' 0x0E = 4 ∨ r' 0x0E = 5)
  have one : Thru late.spec V c (late.Ran P r) := by
    refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (e : d.p.ram 0x0E = u) : Thru late.spec V d (late.Ran P r) := by
      refine (else_half hn hu h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
      · exact .inl (.inl (.hurt Hr o.1))
      · rcases hu with rfl | rfl | rfl
        · exact .inl (.inl (.leaves Hr (.inl o)))
        · exact .inr ⟨Hr, .inl o⟩
        · exact .inl (.inl (.leaves Hr (.inr o)))
      · exact .inr ⟨Hr, .inr o⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have fast := Collided.fast C e
      have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
      refine (half_wide hn hn h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), .inl ?_⟩
      obtain ⟨Hr, nine, o | ⟨g8, A, D⟩⟩ := R.rel
      · exact .inl (.hurt Hr o)
      · obtain ⟨low, high⟩ := x.edge_place f m z hi C e D
        have rv := x.rove_edge f m z r8 v hi C e (W e).1 (W e).2 g8 A D
        have tn := (nine.trans (fast _ (by decide))).trans x.turn
        exact high.imp (fun high => .goes rv Hr tn g8 low high) fun rim => ⟨rv, Hr, tn, g8, low, rim⟩
    · exact gone (.inl rfl) e
    · exact gone (.inr (.inr rfl)) e
    · exact gone (.inr (.inl rfl)) e
  by_cases p : 684032 ≤ placeR c.p.ram
  · refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state ⟨p, by omega⟩) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
      fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    exact R.rel.resolve_right fun k => k.2.elim o.ne.1 o.ne.2
  · exact one.mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.elim id fun k => .inl (.holds k.1 k.2 (by omega))⟩

/-- **How a tick can also end**: he goes on, and the screen's edge and a wall have taken him along. -/
structure Rims (n : Nat) (c c' : Plan.Core) : Prop where
  sound : Falling.Sound c'.p.ram
  rove : Rove c'.p.ram
  herd : Herd (n + 1) (n + 1) c'.p.ram
  nine : c'.p.ram 0x09 = c.p.ram 0x09 + 1
  low : placeR c.p.ram ≤ placeR c'.p.ram + 896
  rim : Rimmed c.p.ram c'.p.ram

/-- **One tick, for a Mario of any size, anywhere on the screen**, left of pixel 3009.5. `ways` is what is asked of the map in front of the collision. -/
theorem edge_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (hi : placeR c.p.ram < 770432)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → 256 * ((hc c.p.ram).L.toNat : Int) ≤ placeR q →
      Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextF n c c' ∨ Rims n c c') := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun r r' => RovedF n r r' ∨ RovedRim n r r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z hi ways w two
    refine (stride_wide rest_follows h' hf two m f e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .inl (.paused k.1.same k.2)⟩
    have wh := f.moved m z x.steered x.moved
    obtain ⟨a, b⟩ := ways _ kl wh.1 wh.2 (f.right_of m z x.steered x.moved)
    exact Thru.drop (x.edge hn f m z e8 w H v a b hi)
  refine ⟨t.1, fun k c' x => ?_⟩
  obtain ⟨one, y⟩ := t.2 k c' x
  have S' : c'.p.ram 0x0E = 8 → Falling.Sound c'.p.ram := fun e' =>
    ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else hn E S H).2 k c' x).2.ram.2.2.resolve_right fun k => k e'
  refine ⟨one, { y with ram := y.ram.1 }, ?_⟩
  rcases y.ram.2 with g | g
  · refine .inl ?_
    cases g with
    | paused same nine =>
      have sm := of_all same
      exact .paused (S' ((sm _ (by decide)).trans S.play.1)) (v.alike sm.alike) sm nine
    | goes rove herd turn does low high => exact .goes (S' does) rove herd turn low high
    | hurt a b => exact .hurt a b
    | leaves a b => exact .leaves a b
    | holds a b d => exact .holds a b d
  · exact .inr ⟨S' g.does, g.rove, g.herd, g.turn, g.low, g.rim⟩

open Stride in
/-- **`edge_tick` with the map as it is carried**: `far_near` for anyone on the screen. `drawn` as there. -/
theorem edge_near (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (hi : placeR c.p.ram < 770432) (drawn : 749952 ≤ placeR c.p.ram → 2704 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextF n c c' ∨ Rims n c c') := by
  have scr := M.screen
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  refine edge_tick hn E S f H v hi fun q e a b l => ⟨M.overhead_on e f.shown (by omega) w (by omega) (by omega),
    (M.soled_on (fun a ha => e a ?_) (by rw [← screen_left] at l; omega) (by omega) fun _ _ => drawn (by omega)).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

/-- **Who is not left of the screen has `NextF`**: he gains at most 640. -/
theorem edge_near_on (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitW c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (hi : placeR c.p.ram < 770432) (drawn : 749952 ≤ placeR c.p.ram → 2704 ≤ Scroll.screen c.p.ram) (on : 0 ≤ Wide.dist c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextF n c c' := by
  have x := edge_near hn E S f H v M hi drawn
  refine ⟨x.1, fun m c' t => ?_⟩
  obtain ⟨a, b, k⟩ := x.2 m c' t
  exact ⟨a, b, k.resolve_right fun k => by have := k.rim.1; omega⟩

#print axioms edge_tick
#print axioms edge_near
#print axioms edge_near_on
end Smb.Level.Surface.Steer
