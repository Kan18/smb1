import Smb.Level.Surface.FlatCarry
import Smb.Level.Surface.EightNext

/-!
# On the flat and by the pole, whatever his size: from the start of a frame to the enemies

`Rove r`: what a frame keeps of him between two frames, for anyone: his footing, `Lifted`, his speed cells, and from pixel 3150 on the invariants of the paths by the pole (`Round.Inv`, `Level`: `From` without
`Quick`, so without a bound on his place). `Rove.inv` has the invariants from pixel 3040 on, and with them `Holds.high`: he takes hold of the pole at `$A4` or higher up.

`Strides`: `Crossing` without `$756`. `Strides.to_foes`: from the collision to the enemies he is `HowR`: `Rove` again, or he holds the pole at `$A4` or higher up, or he is in a pipe or a hole.
The three cases are those of `Eight`: at the pole's columns (`post`), above the screen (`sky`), and short of the pole (`walk`). Nothing is asked of `$754` or `$756`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Unsped Strike Lower Airy restRows rise_foes strike_foes)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Bound.Opening33 (X readX stopped)

variable {r r' s q e : Ram}

/-! ## Between two frames -/

/-- **What is carried**, for a Mario of any size. -/
structure Rove (r : Ram) : Prop where
  grounded : r 0xB5 = 1 → Grounded r
  page : r 0xB5 ≤ 1
  lifted : Lifted r
  sane : Sane (readX r)
  near : r 0xB5 = 1 → 3150 * 256 ≤ placeR r → Round.Inv (footOf r) ∧ Level (footOf r)

/-- It hangs on `$B5` and the cells of the path. -/
theorem Rove.alike (V : Rove r) (h : Alike r r') : Rove r' := by
  have ft : footOf r' = footOf r := congrArg Spot.foot (spot_congr h.2)
  have a : airOf r' = airOf r := congrArg Foot.air ft
  have p : placeR r' = placeR r := congrArg Foot.p ft
  have st : r' 0x1D = r 0x1D := congrArg Foot.st ft
  refine ⟨h.grounded V.grounded, by rw [h.1]; exact V.page, fun one up => ?_, ?_, ?_⟩
  · rw [a, p]; exact V.lifted (h.1.symm.trans one) (by unfold Rising at up ⊢; rwa [a, st] at up)
  · rw [show readX r' = readX r from congrArg Foot.x ft]; exact V.sane
  · rw [h.1, ft, p]; exact V.near

theorem Rove.footed (V : Rove r) (place : 3040 * 256 ≤ placeR r) : Footed r := V.lifted.footed V.grounded place

/-- **The invariants of the paths by the pole, from pixel 3040 on.** -/
theorem Rove.inv (V : Rove r) (one : r 0xB5 = 1) (a : Airy r) (place : 3040 * 256 ≤ placeR r) : Round.Inv (footOf r) ∧ Level (footOf r) := by
  by_cases p : placeR r < 3150 * 256
  · exact (from_ram a V.sane (by omega) (V.grounded one) fun up => .inl ⟨p, (V.footed place).lift one up⟩).inv
  · exact V.near one (by omega)

/-! ## His speed cells -/

/-- His movement keeps `Sane`. -/
theorem sane_moved (e8 : s 0x0E = 8) (land : s 0x74E ≠ 0) (spring : s 0x70E = 0) (sp : speedOk (s 0x57) = true) (ed : Stride.edge (hc s) = true) (wo : (hc s).L < 0xFF00)
    (i : Inside s) (mv : AgreeM q (moveRam s)) (h : Sane (readX s)) : Sane (readX q) := by
  have e : readX q = readX (moveRam s) := congrArg Foot.x (congrArg Spot.foot (spot_congr fun i hi => mv i (path_mcell i hi)))
  obtain ⟨_, c74E, c0E, _, c0A, c0C, cg, _⟩ := source_cells s e8
  have step := Smb.Bound.Opening33.read_raw (Smb.Bound.Opening33.source s)
  rw [Stride.source_x, c0E, e8] at step
  rw [e, Stride.x_move, (place_move spring sp ed wo i).1]
  refine Unit.Sane.paced (p := 0) (p' := 0) h (.inr ⟨_, _, _, _, _, _, _, _, by rw [c74E]; exact land, fun h0 => ⟨(cg h0).2, c0A⟩, fun _ => c0C, step, Stride.speed_ok sp, .inl rfl, rfl, Nat.zero_le _⟩)

def five : List UInt16 := [0x705, 0x33, 0x45, 0x700, 0x703]
/-- What comes behind may stop him. -/
theorem sane_kept (h : Sane (readX q)) (v : e 0x57 = q 0x57 ∨ e 0x57 = 0) (k : ∀ i ∈ five, e i = q i) : Sane (readX e) := by
  have x : readX e = { readX q with v := e 0x57 } := by
    unfold readX; rw [k 0x705 (by decide), k 0x33 (by decide), k 0x45 (by decide), k 0x700 (by decide), k 0x703 (by decide)]
  rw [x]
  rcases v with v | v <;> rw [v]
  · exact h
  · exact h.zero

theorem aside_five (h : Falling.Aside q e) : ∀ i ∈ five, e i = q i := by
  intro i hi
  have g : i ∈ Falling.going := by revert i; decide
  rcases h with h | ⟨a, b, h1, h2, h3⟩
  · exact h i g
  · exact (h3 i g).trans ((h2.1 i (by revert i; decide)).trans (h1 i g))

/-! ## From the start of the frame to the collision -/

/-- **Behind his movement**: `Crossing` without his size. -/
structure Strides (r s : Ram) (c : Plan.Core) : Prop extends Passing r s c where
  falls : Fall.Falls c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  free : c.p.ram 0x747 = 0

variable {c d : Plan.Core} {n : Nat}

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide
private theorem two_kept : ∀ a ∈ wholeOf 0 ++ wholeOf 1, a ∈ allKept.held := fun _ ha => List.mem_append_left _ ha

/-- **From the start of a frame to the collision**, or a paused frame. `cross_with` for any size. -/
theorem stride_with {w : List UInt16} (F : Follows w) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Strides c.p.ram s c' ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a := by
  refine (to_routine_with F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, k9, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes c1 k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨h', k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · have o := F.clear a ha
    exact (m2.same a o.1 o.2.2.1).trans (kl a ha)

/-! ## What the collision leaves -/

/-- What the frame from `r` has done to him at the enemies. -/
inductive HowR (r e : Ram) : Prop
  | goes (rove : Airy e → Rove e) (size : e 0x70B = 0) (free : e 0x747 = 0) (armed : Armed e) (right : ∃ m, Right m e) (low : placeR r ≤ placeR e + 896) (high : placeR e ≤ placeR r + 640)
  | grabs (does : e 0x0E = 4) (height : e 0xCE ≤ 0xA4)
  | leaves (does : e 0x0E = 3 ∨ e 0x0E = 6)

section
variable (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8)
include x

theorem Strides.eight : c.p.ram 0x0E = 8 ∧ c.p.ram 0x70B = 0 :=
  ⟨by simpa [VS.mem] using x.steer (0x0E, .set [8]) (by simp [stSteer]), by simpa [VS.mem] using x.steer (0x70B, .set [0]) (by simp [stSteer])⟩
theorem Strides.stomp : c.p.ram 0x791 = lower (r 0x791) := (x.moved.same _ (by decide) (by decide)).trans (x.steered.ticks _ (by decide))
theorem Strides.downed {k : Foe} (hk : k = 0 ∨ k = 1) (h : Downed k r) : Downed k c.p.ram :=
  Falling.Untouched.downed hk (fun a ha => x.held a (List.mem_append_left _ ha)) h

include f m
/-- **In normal control at the enemies.** -/
theorem Strides.goes (w : Rested r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (e8 : e 0x0E = 8) (V : Airy e → Rove e) (pu : Pushes c.p.ram e)
    (calm : ∀ a ∈ ([0x70B, 0x747, 0x791] : List UInt16), e a = c.p.ram a) (dn : ∀ k : Foe, k = 0 ∨ k = 1 → Downed k c.p.ram → Downed k e) (sc : ∀ a ∈ boxed8, e a = c.p.ram a)
    (b : By1 c.p.ram e) : HowR r e := by
  have mo := f.moved m x.steered.same x.moved
  have es : placeR s = placeR r := congrArg Foot.p x.steered.same.foot
  have g := f.gain m x.steered.same x.moved pu
  have l := b.low
  exact .goes V ((calm _ (by simp)).trans x.eight.2) ((calm _ (by simp)).trans x.free)
    (armed_of w ((calm _ (by simp)).trans x.stomp) fun k hk h => dn k hk (x.downed hk h))
    (f.right m x.steered.same x.moved x.box sc e8 b (by omega) (by omega)) (by omega) (by omega)

include r8
/-- **`Rove` at the enemies**, from what the collision did to his height, his speed and his place. `near` is asked for by the pole only. -/
theorem Strides.rove (V : Rove r) (low : Lower c.p.ram e) (U : Unsped c.p.ram e) (ground : (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1) (pu : Pushes c.p.ram e)
    (v : e 0x57 = c.p.ram 0x57 ∨ e 0x57 = 0) (k : ∀ i ∈ five, e i = c.p.ram i)
    (near : Sane (readX e) → e 0xB5 = 1 → 3150 * 256 ≤ placeR e → Round.Inv (footOf e) ∧ Level (footOf e)) : Rove e := by
  have h := x.steered.same
  have g : Rides s c.p.ram e := ⟨f.sink m r8 h x.moved, f.moves m r8 h, f.air h, low, .inl U⟩
  have V' := V.alike h.alike
  have sn : Sane (readX e) := sane_kept (sane_moved ((h _ (by decide)).trans r8) (by rw [h _ (by decide), (mem_dry m).2]; decide) (h.dry (mem_dry m).1).spring
    (by rw [h _ (by decide)]; exact f.speed) (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world) (h.inside f.inside) x.moved.agree V'.sane) v k
  exact ⟨ground.1, ground.2, g.lifted (f.ground h) V'.lifted ground.1 (f.gain m h x.moved pu), sn, near sn⟩

/-! ### Short of the pole -/

/-- **Short of the pole he goes on, or is in a pipe or a hole**, or holds something: `off` in `to_foes`. -/
theorem Strides.walk (w : Rested r) (V : Rove r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936) (p : Short c.p.ram) (C : Collided c.p.ram e) (e8 : e 0x0E = 8)
    (S : Strike c.p.ram e) (U : Unsped c.p.ram e) : HowR r e := by
  have hq : placeR c.p.ram < 819200 := by have := p.2; omega
  have k := Collided.fast C e8
  have k2 := Collided.two C e8
  have B := Collided.beside C e8
  obtain ⟨a, b⟩ := aside_px B.2 p.1 hq
  have pu : Pushes c.p.ram e := by
    unfold Pushes
    rw [px_place, px_place, a]
    rcases b with b | b | ⟨b, v⟩
    · left; omega
    · left; omega
    · exact .inr ⟨v, by omega⟩
  have b1 : By1 c.p.ram e := ⟨a, b.imp id (.imp id fun k => k.1)⟩
  have h := x.steered.same
  have ground := Soon.Strike.grounded (f.sink m r8 h x.moved) (f.moves m r8 h) (f.air h) S x.eight.1 x.falls.state (by rw [e8]; decide) (fun _ _ => rfl) (f.ground h)
  refine x.goes f m w lo hi e8 (fun _ => x.rove f m r8 V B.1 U ground pu (aside_speed B.2) (aside_five B.2) fun _ _ far => ?_) pu (fun i hi => ?_)
    (fun j hj g => (Falling.Collided.untouched C).downed hj g) (fun i hi => k i (by revert i; decide)) b1
  · have := p.2
    have : placeR e ≤ placeR c.p.ram + 256 := by rcases pu with u | ⟨_, u⟩ <;> omega
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact k2 _ (by simp)
    · exact k _ (by decide)
    · exact k2 _ (by simp)

/-! ### At the pole's columns, on the screen -/

/-- **The invariants of the paths behind a frame that does not take hold of the pole.** -/
theorem Strides.stay (V : Rove r) (p : AtPost c.p.ram) (al : Alike (collided c.p.ram) e) (low : Lower c.p.ram e) (air : Airy e) (sn : Sane (readX e)) :
    Round.Inv (footOf e) ∧ Level (footOf e) := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  have pu : Pushes c.p.ram e := (hit_place si so).same al.2
  by_cases one : s 0xB5 = 1
  · have mo := f.moved m h x.moved
    have es : placeR s = placeR r := congrArg Foot.p h.foot
    have near := p.1.1
    have inv := (V.alike h.alike).inv one (f.air h) (by omega)
    have F : Soon.Frame s c.p.ram e := ⟨f.moves m r8 h one, x.moved.agree, fun _ => si, fun _ => al.2, f.gain m h x.moved pu, pu.most⟩
    exact Round.next inv (F.goes inv p.1).walks
  · have ce := UInt8.le_trans low.2.2 (f.first m r8 h x.moved one p.2)
    have hp : (airOf e).p < 0x600 := by
      show cat (e 0xCE) (e 0x416) < 0x600
      unfold cat; revert ce; generalize e 0xCE = a; generalize e 0x416 = b; intro ce; bv_decide
    exact ⟨⟨sn, .inl (UInt16.lt_trans hp (by decide))⟩, ⟨air.fair, fun s0 => (air.row s0).1, fun _ a0 _ _ => (u16_absurd (UInt16.lt_trans hp (by decide)) a0).elim,
      .inl (UInt16.lt_trans hp (by decide))⟩⟩

/-- **He takes hold of the pole at `$A4` or higher up.** -/
theorem Strides.hold (V : Rove r) (p : AtPost c.p.ram) (on : Holds c.p.ram) : sideInput c.p.ram 0xCE ≤ 0xA4 := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  by_cases one : s 0xB5 = 1
  · have mo := f.moved m h x.moved
    have es : placeR s = placeR r := congrArg Foot.p h.foot
    have near := p.1.1
    obtain ⟨y, _, mv⟩ := presses_at (f.moves m r8 h one) x.moved.agree p.2
    exact on.high ((V.alike h.alike).inv one (f.air h) (by omega)) si mv.treads
  · have ce := f.first m r8 h x.moved one p.2
    rcases near_of si so with a | a
    · exact (u8_absurd (UInt8.lt_of_le_of_lt ce (by decide)) a.y1).elim
    · exact under_a0 a.beside.y
end

/-- The collision by the pole never sets him lower. -/
theorem hit_lower (t : Site q) (d : Soft4 q) : Lower q (collided q) := by
  rcases near_of t d with h | h
  · obtain ⟨hd, sd, _, b⟩ := h.behind
    refine ⟨b.keep _ (by decide), b.keep _ (by decide), ?_⟩
    rw [b.y]
    rcases poleY_or (q 0x86) (q 0xCE) (q 0x9F) hd with e | e <;> rw [e]
    · generalize q 0xCE = u; bv_decide
    · exact UInt8.le_refl _
  · exact ⟨above_same h (by decide) (by decide) (by decide), above_same h (by decide) (by decide) (by decide), by rw [above_same h (by decide) (by decide) (by decide)]; exact UInt8.le_refl _⟩

/-- At the enemies. -/
structure AtR (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  how : HowR r c.p.ram

/-- **At the pole's columns, on the screen.** -/
theorem Strides.post (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (V : Rove r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (p : AtPost c.p.ram) : Thru late.spec [] c (AtR n r) := by
  have h := x.steered.same
  obtain ⟨si, so⟩ := f.site m r8 h x.moved p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _, n4⟩ => ?_
  refine ⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1.1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => ?_,
    n4.trans ((hm _ (by decide) (by decide)).trans x.turn), ?_⟩
  · have k := foe_kept i hi
    rw [a4 i (all_cell (foe_cell k)), hm i (foe_out i k).1 (foe_out i k).2, x.held i hi]
  have kc (i : UInt16) (hi : i ∈ cells) : c4.p.ram i = c3.p.ram i := a4 i (all_cell hi)
  have through (i : UInt16) (hi : i ∈ all) (o : i < 0x800 ∧ inRanges hitRanges i = false) : c4.p.ram i = c.p.ram i := (a4 i hi).trans (hm i o.1 o.2)
  cases hit with
  | free off cc =>
    have al : Alike (collided c.p.ram) c4.p.ram :=
      ⟨(kc _ (by decide)).trans (cc _ (by decide)), fun i hi => (kc i (by revert i; decide)).trans (cc i (mcell_out (path_mcell i hi)))⟩
    have pu : Pushes c.p.ram c4.p.ram := (hit_place si so).same al.2
    have b1 := hit_by1 si so
    have e8 : c4.p.ram 0x0E = 8 := by
      rw [kc _ (by decide), cc _ (by decide)]
      exact (collided_other c.p.ram (by decide) (by decide) (by decide)).trans si.engine
    have L := hit_lower si so
    have low : Lower c.p.ram c4.p.ram := ⟨al.1.trans L.1, (al.2 _ (by decide)).trans L.2.1, by rw [al.2 0xCE (by decide)]; exact L.2.2⟩
    have page : c4.p.ram 0xB5 = c.p.ram 0xB5 := low.1
    have R : Soon.Run s c.p.ram c4.p.ram := {
      sink := f.sink m r8 h x.moved, moves := f.moves m r8 h, air := f.air h, live := si.live, engine := si.engine, spring := si.spring, dry := si.dry
      floor := Soon.Site.under si, tall := fun i hi => al.2 i (by revert i; decide), page := page, calm := fun i hi => al.2 i (by revert i; decide) }
    have ground : (c4.p.ram 0xB5 = 1 → Grounded c4.p.ram) ∧ c4.p.ram 0xB5 ≤ 1 := ⟨R.grounded (f.ground h), by rw [page, p.2]; decide⟩
    refine x.goes f m w lo hi e8 (fun air => x.rove f m r8 V low (fun _ _ up => R.rises up) ground pu ?_ (fun i hi => ?_) fun sn _ _ => x.stay f m r8 V p al low air sn) pu
      (fun i hi => ?_) (fun k hk g => ?_) (fun i hi => ?_) ?_
    · rw [al.2 0x57 (by decide)]; exact hit_speed si so
    · exact (al.2 i (by revert i; decide)).trans (collided_other c.p.ram (by revert i; decide) (by revert i; decide) (by revert i; decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact through _ (all_cell (by decide)) (by decide)
      · exact through _ (all_cell (by decide)) (by decide)
      · exact through _ (all_tick (by decide)) (by decide)
    · refine Falling.Untouched.downed hk (fun i hi => ?_) g
      have o := foe_kept i (two_kept i hi)
      exact through i (all_cell (foe_cell o)) (foe_out i o)
    · exact through i (all_cell (by revert i; decide)) (by revert i; decide)
    · unfold By1 Push.px at b1 ⊢
      rw [al.2 0x400 (by decide), al.2 0x6D (by decide), al.2 0x86 (by decide)]; exact b1
  | pole on held =>
    obtain ⟨u, v, eu, ev, k⟩ := held
    exact .grabs (by rw [kc _ (by decide), ← ev]; exact k.routine) (by rw [kc _ (by decide), ← ev, k.height, eu]; exact x.hold f m r8 V p on)

/-! ### Above the screen -/

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ five ++
    [0x57, 0x0E, 0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400, 0x09, 0x70B, 0x747, 0x791]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen there is no collision.** -/
theorem Strides.sky (x : Strides r s c) (f : Fit8 r) (m : late.Mem r) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r) (lo : 770432 ≤ placeR r) (hi : placeR r < 1047936)
    (z : c.p.ram 0xB5 = 0) : Thru late.spec V c (AtR n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, z]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have eB : d.p.ram 0xB5 = c.p.ram 0xB5 := e _ (by simp)
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have pu : Pushes c.p.ram d.p.ram := .inl (by unfold placeR; rw [e 0x6D (by simp), e 0x86 (by simp), e 0x400 (by simp)]; exact Int.le_refl _)
  have no {P : Prop} (one : d.p.ram 0xB5 = 1) : P := by rw [eB, z] at one; exact absurd one (by decide)
  have low : Lower c.p.ram d.p.ram := ⟨eB, e _ (by simp), by rw [e 0xCE (by simp)]; exact UInt8.le_refl _⟩
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    (e _ (by simp)).trans x.turn, x.goes f m w lo hi ((e _ (by simp)).trans x.eight.1) (fun _ => x.rove f m r8 v low (fun one => by rw [z] at one; exact absurd one (by decide))
      ⟨fun one => no one, by rw [eB, z]; decide⟩ pu (.inl (e _ (by simp))) (fun a ha => e a (by simp [ha])) fun _ one => no one) pu (fun a ha => e a ?_) (fun k hk g => ?_)
      (fun a ha => e a (by simp [ha])) b1⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hy))))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp
  · exact Falling.Untouched.downed hk (fun a ha => e a (by simp [two_kept a ha])) g

#print axioms Strides.walk
#print axioms Strides.post
#print axioms Strides.sky
end Smb.Level.Surface.Steer
