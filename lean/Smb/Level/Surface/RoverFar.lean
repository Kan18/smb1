import Smb.Level.Surface.RoverTick
import Smb.Level.Surface.OffPole
import Smb.Level.Surface.HaltWide
import Smb.Level.Play.BackAlive

/-!
# One tick left of pixel 3009.5, whatever his size

`far_tick`: as `rover_tick`, from the exit pipe to pixel 3009.5. There the goombas need not be left of him, so he may stomp one. `far_near` is that with the map as `Mapping`.

* `half_wide`: the enemies' half with any contact, for any size (`half_off` is for a small Mario). His place and speeds are as they were if he is still in normal control. Its check is `halt_wide8`.
* `Strides.rove_far`: `Rove` behind the frame, with or without a stomp.

`NextF.holds`: that he does not take hold of anything is known from pixel 2672 on (`short_end`). Left of it his probes read column 6 of the first half of the block buffer, where the pole's tiles are drawn
later on; that they are not there yet is not in `Mapping`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Airy restRows Unsped Strike Lower)
open Smb.Level.Surface.Hits (After)
open Smb.Bound.SpeedLink (hc)
open Smb.Level.Surface.Falling (headRows brows soles)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-! ## The enemies' half -/

attribute [local irreducible] late last in
/-- **His place and speeds from the enemies to the end of the frame**, for any size and any contact, if he is in normal control there. -/
theorem wide_back (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ (c'.p.ram 0x0E = 8 → Drift c.p.ram c'.p.ram) := by
  obtain ⟨hint, ok⟩ := Halt.halt_wide8
  have k : Has (tailBox [] 8 [(0x70B, .set [0])] [(0x747, .set [0])]).cells c.p.ram := fun d hd => by
    simp only [tailBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e]
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · exact b _ (by simp [bodyC])
    · simp [VS.mem, z]
    · simp [VS.mem, z7]
    · exact b _ (by simp [bodyC])
  have f : last.Fit (tailBox [] 8 [(0x70B, .set [0])] [(0x747, .set [0])]) c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  have T : Truck Halt.lastKit.watch last.listEnd 0 0 (Scroll.screen c.p.ram) c.p.ram := ⟨False.elim, False.elim, Nat.zero_le _, Nat.le_refl _⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) Halt.lastKit.tailBack _ _ _ _ ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Kit.need_back False.elim T)).mono fun c' t => ?_
  cases t with
  | done a _ _ _ _ t => exact ⟨a.pc, fun e8 => (Kit.back_alive t T False.elim e8).1⟩
  | fit l e => cases e

/-- **Any contact, for any size**: something has interrupted him, or he is as at the enemies, but perhaps for a stomp. -/
theorem half_wide {n0 n1 : Nat} (h0 : n0 ≤ 5000) (h1 : n1 ≤ 5000) (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram)
    (H : Herd n0 n1 c.p.ram) (e : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) (w : Armed c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Herd (n0 + 1) (n1 + 1) r' ∧ r' 0x09 = r 0x09 ∧ (Hits.Out r' ∨ (r' 0x0E = 8 ∧ After r r' ∧ Drift r r'))) c.p.ram) :=
  (Thru.both (half_after h0 h1 h b H e z w) (wide_back h b e z z7) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ x => x.1)).mono
    fun c' ⟨R, _, S⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.1.1, R.rel.2, by
      have A := R.rel.1.2
      have on (e8 : c'.p.ram 0x0E = 8) : Hits.Out c'.p.ram ∨ (c'.p.ram 0x0E = 8 ∧ After c.p.ram c'.p.ram ∧ Drift c.p.ram c'.p.ram) := .inr ⟨e8, A, S e8⟩
      rcases id A with o | k | k | ⟨k, _⟩
      · exact .inl o
      · exact on ((k _ (by decide)).trans e)
      · exact on ((k.rest _ (by decide)).trans e)
      · exact on ((k.rest _ (by decide)).trans e)⟩

/-! ## What is carried -/

/-- `aside_px` anywhere but at the ends of the world. -/
theorem aside_wide (h : Falling.Aside q e) (lo : 256 ≤ placeR q) (hi : placeR q < 16776960) :
    e 0x400 = q 0x400 ∧ (Push.px e = Push.px q ∨ Push.px e + 1 = Push.px q ∨ (Push.px e = Push.px q + 1 ∧ (q 0x57 = 0 ∨ 0x80 ≤ q 0x57))) := by
  have p : 1 ≤ Push.px q ∧ Push.px q < 65535 := by
    have := (q 0x400).toNat_lt
    unfold placeR at lo hi; unfold Push.px; omega
  have go {a b : Ram} (s : Falling.Still a b) : b 0x400 = a 0x400 ∧ Push.px b = Push.px a ∧ b 0x57 = a 0x57 :=
    ⟨s _ (by decide), by unfold Push.px; rw [s _ (by decide), s _ (by decide)], s _ (by decide)⟩
  rcases h with h | ⟨a, b, h1, h2, h3⟩
  · exact ⟨(go h).1, .inl (go h).2.1⟩
  obtain ⟨a1, a2, a3⟩ := go h1
  obtain ⟨b1, b2, _⟩ := go h3
  refine ⟨(b1.trans (h2.1 _ (by decide))).trans a1, ?_⟩
  rw [b2]
  rcases h2.2 with ⟨_, k1, k2⟩ | ⟨_, ⟨_, k⟩ | ⟨k0, k⟩⟩
  · exact .inl (by rw [← a2]; unfold Push.px; rw [k1, k2])
  · rw [a2] at k; exact .inr (.inl (by omega))
  · rw [a2] at k; rw [a3] at k0
    exact .inr (.inr ⟨by omega, back_speed _ (by simpa using k0)⟩)

theorem place_drift (D : Drift e r') : placeR r' = placeR e := by
  unfold placeR; rw [D.own 0x6D (by decide), D.own 0x86 (by decide), D.own 0x400 (by decide)]

section
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8)
include x f m

/-- **Where he is behind the frame.** -/
theorem Strides.far_place (lo : 656000 ≤ placeR r) (hi : placeR r < 770432) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) (D : Drift e r') :
    Pushes c.p.ram r' ∧ placeR r ≤ placeR r' + 896 ∧ placeR r' ≤ placeR r + 640 := by
  have h := x.steered.same
  have mo := f.moved m h x.moved
  have es : placeR s = placeR r := congrArg Foot.p h.foot
  obtain ⟨a, b⟩ := aside_wide (Collided.beside C e8).2 (by omega) (by omega)
  have k : placeR r' = placeR e := place_drift D
  have low : placeR c.p.ram ≤ placeR e + 256 := by
    rw [px_place, px_place, a]; rcases b with b | b | ⟨b, _⟩ <;> omega
  have pu : Pushes c.p.ram r' := by
    unfold Pushes
    rw [k, px_place, px_place, a]
    rcases b with b | b | ⟨b, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  have g := f.gain m h x.moved pu
  exact ⟨pu, by omega, by omega⟩

include r8
/-- **`Rove` behind the frame**, with or without a stomp. -/
theorem Strides.rove_far (V : Rove r) (lo : 656000 ≤ placeR r) (hi : placeR r < 770432) (C : Collided c.p.ram e) (e8 : e 0x0E = 8)
    (S : Strike c.p.ram e) (U : Unsped c.p.ram e) (g8 : r' 0x0E = 8) (A : After e r') (D : Drift e r') : Rove r' := by
  have h := x.steered.same
  have V' := V.alike h.alike
  have es : placeR s = placeR r := congrArg Foot.p h.foot
  obtain ⟨pu, _, high⟩ := x.far_place f m lo hi C e8 D
  have B := Collided.beside C e8
  have rest := after_rest A g8
  have ground := footing_of (fun i hi => rest i (by revert i; decide))
    (Soon.Strike.grounded (f.sink m r8 h x.moved) (f.moves m r8 h) (f.air h) S x.eight.1 x.falls.state (by rw [e8]; decide) (fun _ _ => rfl) (f.ground h))
  have low : Lower c.p.ram r' := B.1.trans ⟨rest _ (by decide), rest _ (by decide), by rw [rest 0xCE (by decide)]; exact UInt8.le_refl _⟩
  have dr := Falling.Collided.drops C e8
  have stomp {v : UInt8} (S : Hits.Stomped v e r') : Stomps c.p.ram r' := by
    refine ⟨S.up, ⟨(S.rest _ (by decide)).trans dr.pull.1, (S.rest _ (by decide)).trans dr.pull.2⟩, ?_⟩
    rcases dr.speed with k | k | k
    · rw [← k]; exact S.down.1
    · have := S.down.1; rw [k] at this; exact absurd this (by decide)
    · exact UInt8.le_trans (by decide) k
  have rises : Unsped c.p.ram r' ∨ (placeR s < 770432 ∧ Stomps c.p.ram r') := by
    rcases A with o | p | S | ⟨S, _⟩
    · exact absurd g8 o.ne
    · refine .inl fun one lo up => ?_
      have v (i : UInt16) (hi : i ∈ (0x1D : UInt16) :: Falling.vert) := p i (by revert i; decide)
      have ae : airOf r' = airOf e := airOf_congr fun i hi => v i (by revert i; decide)
      rw [ae]
      refine U one lo ?_
      unfold Rising at up ⊢; rwa [ae, v 0x1D (by decide)] at up
    · exact .inr ⟨by omega, stomp S⟩
    · exact .inr ⟨by omega, stomp S⟩
  have g : Rides s c.p.ram r' := ⟨f.sink m r8 h x.moved, f.moves m r8 h, f.air h, low, rises⟩
  have v5 : r' 0x57 = c.p.ram 0x57 ∨ r' 0x57 = 0 := by
    rcases D.speed with k | k
    · rw [k]; exact aside_speed B.2
    · exact .inr k
  have sn := sane_kept (sane_moved ((h _ (by decide)).trans r8) (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring
    (by rw [h _ (by decide)]; exact f.speed) (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world) (h.inside f.inside) x.moved.agree V'.sane) v5
    fun i hi => (D.own i (by revert i; decide)).trans (aside_five B.2 i hi)
  exact ⟨ground.1, ground.2, g.lifted (f.ground h) V'.lifted ground.1 (f.gain m h x.moved pu), sn, fun _ far => by omega⟩
end

/-! ## The frame -/

/-- **What a frame does**: `r` before it, `r'` behind it. -/
inductive RovedF (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a) (nine : r' 0x09 = r 0x09)
  | goes (rove : Rove r') (herd : Herd (n + 1) (n + 1) r') (turn : r' 0x09 = r 0x09 + 1) (does : r' 0x0E = 8) (low : placeR r ≤ placeR r' + 896) (high : placeR r' ≤ placeR r + 640)
  | hurt (herd : Herd (n + 1) (n + 1) r') (out : Hits.Out r')
  | leaves (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 3 ∨ r' 0x0E = 6)
  | holds (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 4 ∨ r' 0x0E = 5) (early : placeR r < 684672)

/-- **From the collision to the end of the frame.** -/
theorem Strides.far (hn : n ≤ 5000) (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r)
    (over : Overhead c.p.ram) (soled : Soled c.p.ram) (lo : 656000 ≤ placeR r) (hi : placeR r < 770432) : Thru late.spec V c (late.Ran (RovedF n) r) := by
  have mo := f.moved m x.steered.same x.moved
  have one : Thru late.spec V c (late.Ran (fun r r' => RovedF n r r' ∨ Herd (n + 1) (n + 1) r' ∧ (r' 0x0E = 4 ∨ r' 0x0E = 5)) r) := by
    refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (e : d.p.ram 0x0E = u) :
        Thru late.spec V d (late.Ran (fun r r' => RovedF n r r' ∨ Herd (n + 1) (n + 1) r' ∧ (r' 0x0E = 4 ∨ r' 0x0E = 5)) r) := by
      refine (else_half hn hu h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
      · exact .inl (.hurt Hr o.1)
      · rcases hu with rfl | rfl | rfl
        · exact .inl (.leaves Hr (.inl o))
        · exact .inr ⟨Hr, .inl o⟩
        · exact .inl (.leaves Hr (.inr o))
      · exact .inr ⟨Hr, .inr o⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have fast := Collided.fast C e
      have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
      refine (half_wide hn hn h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), .inl ?_⟩
      obtain ⟨Hr, nine, o | ⟨g8, A, D⟩⟩ := R.rel
      · exact .hurt Hr o
      · obtain ⟨_, low, high⟩ := x.far_place f m lo hi C e D
        exact .goes (x.rove_far f m r8 v lo hi C e (W e).1 (W e).2 g8 A D) Hr ((nine.trans (fast _ (by decide))).trans x.turn) g8 low high
    · exact gone (.inl rfl) e
    · exact gone (.inr (.inr rfl)) e
    · exact gone (.inr (.inl rfl)) e
  by_cases p : 684032 ≤ placeR c.p.ram
  · refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state ⟨p, by omega⟩) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
      fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
    exact R.rel.resolve_right fun k => k.2.elim o.ne.1 o.ne.2
  · exact one.mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, R.rel.elim id fun k => .holds k.1 k.2 (by omega)⟩

/-- **How a tick ends**: `c` before it, `c'` behind it. -/
inductive NextF (n : Nat) (c c' : Plan.Core) : Prop
  | paused (sound : Falling.Sound c'.p.ram) (rove : Rove c'.p.ram) (same : Same c.p.ram c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09)
  /-- He goes on, under control; perhaps he has stomped a goomba. -/
  | goes (sound : Falling.Sound c'.p.ram) (rove : Rove c'.p.ram) (herd : Herd (n + 1) (n + 1) c'.p.ram) (nine : c'.p.ram 0x09 = c.p.ram 0x09 + 1)
      (low : placeR c.p.ram ≤ placeR c'.p.ram + 896) (high : placeR c'.p.ram ≤ placeR c.p.ram + 640)
  /-- Something interrupts him. -/
  | hurt (herd : Herd (n + 1) (n + 1) c'.p.ram) (out : Hits.Out c'.p.ram)
  /-- Into a pipe or a hole. -/
  | leaves (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  /-- He holds something: not excluded short of pixel 2674.5 (see the header). -/
  | holds (herd : Herd (n + 1) (n + 1) c'.p.ram) (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) (early : placeR c.p.ram < 684672)

/-- **One tick, for a Mario of any size**, from pixel 2562.5 to 3009.5. `ways` is what is asked of the map in front of the collision. -/
theorem far_tick (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : 656000 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 770432)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextF n c c' := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := RovedF n) E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi ways w two
    refine (stride_with rest_follows h' hf two m f.toFit7 e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .paused k.1.same k.2⟩
    have wh := f.moved m x.steered.same x.moved
    obtain ⟨a, b⟩ := ways _ kl wh.1 wh.2
    exact Thru.drop (x.far hn f m e8 w H v a b lo hi)
  refine ⟨t.1, fun k c' x => ?_⟩
  obtain ⟨one, y⟩ := t.2 k c' x
  have S' : c'.p.ram 0x0E = 8 → Falling.Sound c'.p.ram := fun e' =>
    ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else hn E S H).2 k c' x).2.ram.2.2.resolve_right fun k => k e'
  refine ⟨one, { y with ram := y.ram.1 }, ?_⟩
  cases y.ram.2 with
  | paused same nine =>
    have sm := of_all same
    exact .paused (S' ((sm _ (by decide)).trans S.play.1)) (v.alike sm.alike) sm nine
  | goes rove herd turn does low high => exact .goes (S' does) rove herd turn low high
  | hurt a b => exact .hurt a b
  | leaves a b => exact .leaves a b
  | holds a b d => exact .holds a b d

open Stride in
/-- **`far_tick` with the map as it is carried**, for anyone left of pixel 3009.5. `drawn`: from pixel 2929.5 on column 191's floor has to be drawn, which it is with the screen at pixel 2704. -/
theorem far_near (hn : n ≤ 5000) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : Fit8 c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (seen : shown (hc c.p.ram) = true) (hi : placeR c.p.ram < 770432) (drawn : 749952 ≤ placeR c.p.ram → 2704 ≤ Scroll.screen c.p.ram) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ NextF n c c' := by
  have px := Wide.gap_place f.inside f.world
  have g : 4 ≤ Wide.gap c.p.ram := UInt16.le_iff_toNat_le.1 f.inside.1
  have scr := M.screen
  have pl := px_place c.p.ram
  have sub := (c.p.ram 0x400).toNat_lt
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  refine far_tick hn E S f H v (by omega) hi fun q e a b => ⟨M.overhead_on e seen (by omega) w (by omega) (by omega),
    (M.soled_on (fun a ha => e a ?_) (by omega) (by omega) fun _ _ => drawn (by omega)).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

#print axioms far_tick
#print axioms far_near
end Smb.Level.Surface.Steer
