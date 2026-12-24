import Smb.Level.Surface.EdgePole
import Smb.Level.Surface.RoverTick

/-!
# One tick on the flat and by the pole, whatever his size, also at the screen's edges

`edge_rover`: `rover_tick` with `FitE` for `Fit8`, from pixel 3009.5 to 3162. It ends as `NextR` says, or as `Rims` (left of pixel 3090 only). `edge_rover_near` is that with the map as `Mapping`.

The steps are those of `RoverStep`: from the collision to the enemies (`AtE`) at the pole's columns (`edge_post`), above the screen (`edge_sky`) and short of the pole (`edge_walk`).
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3009.5: the goombas are left of him. -/
local notation "begin_" => 770432
/-- Pixel 3090: from here on he is not at the screen's left edge (`FitE.gap`). -/
local notation "clear" => 791040
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Room (lower)
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Unsped Strike Lower Airy restRows headRows brows soles)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.SpeedLink (hc)
open Smb.Bound.Opening33 (X readX stopped)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-! ## At the enemies -/

/-- He goes on, and the screen's edge and a wall have taken him along. -/
structure HowRim (r e : Ram) : Prop where
  rove : Airy e → Rove e
  size : e 0x70B = 0
  free : e 0x747 = 0
  armed : Armed e
  right : ∃ m, Right m e
  low : placeR r ≤ placeR e + 896
  rim : Rimmed r e

structure AtE (n : Nat) (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xAEF6 0xF9 .top c
  body : Has bodyC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  herd : Herd n n c.p.ram
  turn : c.p.ram 0x09 = r 0x09 + 1
  how : HowR r c.p.ram ∨ HowRim r c.p.ram

/-- `RovedRim`, before it is known that he is `Airy`. -/
structure RovedRimA (n : Nat) (r r' : Ram) : Prop where
  rove : Airy r' → Rove r'
  herd : Herd (n + 1) (n + 1) r'
  turn : r' 0x09 = r 0x09 + 1
  does : r' 0x0E = 8
  low : placeR r ≤ placeR r' + 896
  rim : Rimmed r r'

/-- **From the enemies to the end of the frame.** -/
theorem AtE.ends (hn : n ≤ 401) (x : AtE n r c) : Thru late.spec V c (late.Ran (fun r r' => Roved n r r' ∨ RovedRimA n r r') r) := by
  rcases x.how with h | h
  · exact (AtR.ends hn ⟨x.here, x.body, x.saved, x.herd, x.turn, h⟩).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
  · obtain ⟨m, g⟩ := h.right
    refine (Thru.both (Hits.half_far hn hn x.here x.body x.herd g h.size h.armed) (Hits.half_path hn hn x.here x.body x.herd g) (List.mem_singleton.2 rfl)
      (fun _ R => R.here.pc) (fun _ R => R.here.pc)).mono fun c2 ⟨R, P⟩ => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (x.saved i hi), ?_⟩
    obtain ⟨H, nine, w⟩ := P.rel
    rcases w with o | ⟨e8, k⟩
    · exact .inl (.hurt H o)
    have al : Alike c.p.ram c2.p.ram := ⟨k _ List.mem_cons_self, fun i hi => k i (List.mem_cons_of_mem _ hi)⟩
    have p := place_same al.2
    refine .inr ⟨fun a => (h.rove (a.keeps (fun i hi => (al.2 i (by revert i; decide)).symm) (.inl (al.2 _ (by decide)).symm))).alike al, H, nine.trans x.turn, e8, by rw [p]; exact h.low,
      h.rim.1, ?_⟩
    have := h.rim.2
    unfold Push.px at this ⊢; rw [al.2 0x6D (by decide), al.2 0x86 (by decide)]; exact this

/-! ## What the collision leaves -/

theorem level_grounded (h : Level (footOf e)) : Grounded e :=
  ⟨fun n => h.deep.resolve_right fun k => n k.1, fun _ => h.deep.elim (fun k => UInt16.lt_trans k (by decide)) (·.2.2)⟩

/-- By the pole he rises behind the collision only as he did before it. -/
theorem hit_unsped (t : Site q) (al : Alike (collided q) e) : Unsped q e := fun _ _ up => by
  have ae : airOf e = airOf (collided q) := airOf_congr fun i hi => al.2 i (by revert i; decide)
  have es : e 0x1D = collided q 0x1D := al.2 _ (by decide)
  rcases collided_air t.live t.engine t.spring with ⟨c, _⟩ | ⟨_, k | ⟨_, k⟩⟩
  · exact absurd (es.trans c) up.1
  · exact ae.trans k
  · have w := up.2.1
    rw [ae, k] at w
    have : (bumped (airOf q)).w = 0x100 ||| ((airOf q).w &&& 0xFF) := rfl
    rw [this] at w; generalize (airOf q).w = v at *; exfalso; bv_decide

section
variable (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8)
include x f m z

/-- **In normal control at the enemies.** -/
theorem Strides.edge_goes (w : Rested r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (e8 : e 0x0E = 8) (V : Airy e → Rove e) (pu : Pushes c.p.ram e)
    (calm : ∀ a ∈ ([0x70B, 0x747, 0x791] : List UInt16), e a = c.p.ram a) (dn : ∀ k : Foe, k = 0 ∨ k = 1 → Downed k c.p.ram → Downed k e) (sc : ∀ a ∈ boxed8, e a = c.p.ram a)
    (b : By1 c.p.ram e) : HowR r e ∨ HowRim r e := by
  have mo := f.moved m z x.steered x.moved
  have l := b.low
  have size := (calm _ (by simp)).trans x.eight.2
  have free := (calm _ (by simp)).trans x.free
  have armed := armed_of w ((calm _ (by simp)).trans x.stomp) fun k hk h => dn k hk (x.downed hk h)
  have right := FitW.right f.toFitW m z x.steered x.moved x.box sc e8 b (by omega) (by omega)
  rcases f.gain m z x.steered x.moved pu with g | g
  · exact .inl (.goes V size free armed right (by omega) g)
  · exact .inr ⟨V, size, free, armed, right, by omega, g⟩

include r8
/-- **`Rove` at the enemies**, from what the collision did to his height, his speed and his place. -/
theorem Strides.edge_rove (V : Rove r) (low : Lower c.p.ram e) (U : Unsped c.p.ram e) (ground : (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1) (pu : Pushes c.p.ram e)
    (v : e 0x57 = c.p.ram 0x57 ∨ e 0x57 = 0) (k : ∀ i ∈ five, e i = c.p.ram i)
    (near : Sane (readX e) → e 0xB5 = 1 → 3150 * 256 ≤ placeR e → Round.Inv (footOf e) ∧ Level (footOf e)) : Rove e := by
  have h := x.steered.same
  have V' := V.alike h.alike
  have es : placeR s = placeR r := congrArg Foot.p h.foot
  have sn : Sane (readX e) := sane_kept (f.sane m h r8 x.moved V'.sane) v k
  exact ⟨ground.1, ground.2, Strolls.lifted_on (f.sink m h r8 x.moved) (f.strolls m h r8) (f.air h) low U (f.ground h) V'.lifted
    (by rw [es]; exact lifted_gain (f.gain m z x.steered x.moved pu)), sn, near sn⟩

/-- **Short of the pole he goes on**: `Strides.walk`. -/
theorem Strides.edge_walk (w : Rested r) (V : Rove r) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (p : Short c.p.ram) (C : Collided c.p.ram e) (e8 : e 0x0E = 8)
    (S : Strike c.p.ram e) (U : Unsped c.p.ram e) : HowR r e ∨ HowRim r e := by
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
  have ground := Strolls.grounded (f.sink m h r8 x.moved) (f.strolls m h r8) (f.air h) S x.eight.1 x.falls.state (by rw [e8]; decide) (f.ground h)
  refine x.edge_goes f m z w lo hi e8 (fun _ => x.edge_rove f m z r8 V B.1 U ground pu (aside_speed B.2) (aside_five B.2) fun _ _ far => ?_) pu (fun i hi => ?_)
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

/-- **His step there, and the invariants behind it**, if he was on the screen before. -/
theorem Strides.edge_step (V : Rove r) (hi : placeR r < mast) (p : AtPost c.p.ram) (one : s 0xB5 = 1) :
    r 0xB5 = 1 ∧ (Round.Inv (footOf r) ∧ Level (footOf r)) ∧ ∃ y : X, readX c.p.ram = stopped y y.v ∧ Round.Takes (footOf r) y (placeR c.p.ram) (airOf c.p.ram) ∧
      Lands y (placeR c.p.ram) (airOf c.p.ram) (footOf (collided c.p.ram)) ∧ Round.Inv (footOf (collided c.p.ram)) ∧ Level (footOf (collided c.p.ram)) := by
  have o : r 0xB5 = 1 := (x.steered.same _ (by decide)).symm.trans one
  obtain ⟨si, _⟩ := f.site m z x.steered x.moved r8 p
  have mo := f.moved m z x.steered x.moved
  have near := p.1.1
  have inv := V.inv o f.airy (by omega)
  obtain ⟨y, hx, tk⟩ := f.takes m x.steered x.moved r8 (by omega) one p.2
  exact ⟨o, inv, y, hx, tk, collided_takes inv si hx tk (by omega)⟩

/-- **The invariants of the paths behind a frame that does not take hold of the pole.** -/
theorem Strides.edge_stay (V : Rove r) (hi : placeR r < mast) (p : AtPost c.p.ram) (al : Alike (collided c.p.ram) e) (low : Lower c.p.ram e) (air : Airy e) (sn : Sane (readX e)) :
    Round.Inv (footOf e) ∧ Level (footOf e) := by
  by_cases one : s 0xB5 = 1
  · obtain ⟨_, _, _, _, _, _, k⟩ := x.edge_step f m z r8 V hi p one
    rwa [show footOf e = footOf (collided c.p.ram) from congrArg Spot.foot (spot_congr al.2)]
  · have ce := UInt8.le_trans low.2.2 (f.first m x.steered.same r8 x.moved one p.2)
    have hp : (airOf e).p < 0x600 := by
      show cat (e 0xCE) (e 0x416) < 0x600
      unfold cat; revert ce; generalize e 0xCE = a; generalize e 0x416 = b; intro ce; bv_decide
    exact ⟨⟨sn, .inl (UInt16.lt_trans hp (by decide))⟩, ⟨air.fair, fun s0 => (air.row s0).1, fun _ a0 _ _ => (u16_absurd (UInt16.lt_trans hp (by decide)) a0).elim,
      .inl (UInt16.lt_trans hp (by decide))⟩⟩

/-- **He takes hold of the pole at `$A4` or higher up.** -/
theorem Strides.edge_hold (V : Rove r) (hi : placeR r < mast) (p : AtPost c.p.ram) (on : Holds c.p.ram) : sideInput c.p.ram 0xCE ≤ 0xA4 := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  have mo := f.moved m z x.steered x.moved
  by_cases one : s 0xB5 = 1
  · obtain ⟨_, inv, y, _, tk, _⟩ := x.edge_step f m z r8 V hi p one
    exact on.takes inv si tk (by omega)
  · have ce := f.first m x.steered.same r8 x.moved one p.2
    rcases near_of si so with a | a
    · exact (u8_absurd (UInt8.lt_of_le_of_lt ce (by decide)) a.y1).elim
    · exact under_a0 a.beside.y

/-- His footing there. -/
theorem Strides.edge_ground (V : Rove r) (hi : placeR r < mast) (p : AtPost c.p.ram) (al : Alike (collided c.p.ram) e) (low : Lower c.p.ram e) :
    (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 := by
  refine ⟨fun _ => ?_, by rw [low.1, p.2]; decide⟩
  by_cases one : s 0xB5 = 1
  · obtain ⟨_, _, _, _, _, _, k⟩ := x.edge_step f m z r8 V hi p one
    exact level_grounded (by rw [show footOf e = footOf (collided c.p.ram) from congrArg Spot.foot (spot_congr al.2)]; exact k.2)
  · have ce := UInt8.le_trans low.2.2 (f.first m x.steered.same r8 x.moved one p.2)
    have hp : (airOf e).p < 0x600 := by
      show cat (e 0xCE) (e 0x416) < 0x600
      unfold cat; revert ce; generalize e 0xCE = a; generalize e 0x416 = b; intro ce; bv_decide
    exact ⟨fun _ => UInt16.lt_trans hp (by decide), fun _ => UInt16.lt_trans hp (by decide)⟩
end

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem foe_out : ∀ i ∈ foes, i < 0x800 ∧ inRanges hitRanges i = false := by
  have : (foes.all fun a => decide (a < 0x800) && !inRanges hitRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges hitRanges a = false := by decide

/-- **At the pole's columns, on the screen.** -/
theorem Strides.edge_post (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (V : Rove r) (lo : begin_ ≤ placeR r)
    (hi : placeR r < mast) (p : AtPost c.p.ram) : Thru late.spec [] c (AtE n r) := by
  obtain ⟨si, so⟩ := f.site m z x.steered x.moved r8 p
  refine (Thru.drop (the_hit x.here x.stack si so)).bind fun c3 ⟨h3, k3, hit, hm⟩ => ?_
  refine (Thru.drop (from_collision_time h3 k3)).mono fun c4 ⟨h4, b, a4, s4, _, n4⟩ => ?_
  refine ⟨h4, b, fun i hi => (s4 i hi).trans ((hm i (saved_out i hi).1 (saved_out i hi).2).trans (x.base i hi)), H.same fun i hi => ?_,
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
    refine x.edge_goes f m z w lo (by omega) e8 (fun air => x.edge_rove f m z r8 V low (hit_unsped si al) (x.edge_ground f m z r8 V hi p al low) pu ?_ (fun i hi => ?_)
      fun sn _ _ => x.edge_stay f m z r8 V hi p al low air sn) pu (fun i hi => ?_) (fun k hk g => ?_) (fun i hi => ?_) ?_
    · rw [al.2 0x57 (by decide)]; exact hit_speed si so
    · exact (al.2 i (by revert i; decide)).trans (collided_other c.p.ram (by revert i; decide) (by revert i; decide) (by revert i; decide))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact through _ (all_cell (by decide)) (by decide)
      · exact through _ (all_cell (by decide)) (by decide)
      · exact through _ (all_tick (by decide)) (by decide)
    · refine Falling.Untouched.downed hk (fun i hi => ?_) g
      have o := foe_kept i (List.mem_append_left _ hi)
      exact through i (all_cell (foe_cell o)) (foe_out i o)
    · exact through i (all_cell (by revert i; decide)) (by revert i; decide)
    · unfold By1 Push.px at b1 ⊢
      rw [al.2 0x400 (by decide), al.2 0x6D (by decide), al.2 0x86 (by decide)]; exact b1
  | pole on held =>
    obtain ⟨u, v, eu, ev, k⟩ := held
    exact .inl (.grabs (by rw [kc _ (by decide), ← ev]; exact k.routine) (by rw [kc _ (by decide), ← ev, k.height, eu]; exact x.edge_hold f m z r8 V hi p on))

/-! ### Above the screen -/

private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ saved ++ allKept.held ++ boxed8 ++ five ++
    [0x57, 0x0E, 0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400, 0x09, 0x70B, 0x747, 0x791]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **Above the screen there is no collision.** -/
theorem Strides.edge_sky (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r) (lo : begin_ ≤ placeR r)
    (hi : placeR r < 1047936) (zero : c.p.ram 0xB5 = 0) : Thru late.spec V c (AtE n r) := by
  have b := behind_of x.stack x.steer
  have kc : Has skyC c.p.ram := fun d hd => by
    simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · simp [VS.mem, zero]
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
    · exact b _ (by simp [Falling.behindC, Falling.homeC])
  refine (sky_run x.here kc).mono fun d ⟨h', s', _⟩ => ?_
  have e := clear_of s' sky_out
  have eB : d.p.ram 0xB5 = c.p.ram 0xB5 := e _ (by simp)
  have b1 : By1 c.p.ram d.p.ram := By1.still fun a ha => e a (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp)
  have pu : Pushes c.p.ram d.p.ram := .inl (by unfold placeR; rw [e 0x6D (by simp), e 0x86 (by simp), e 0x400 (by simp)]; exact Int.le_refl _)
  have no {P : Prop} (one : d.p.ram 0xB5 = 1) : P := by rw [eB, zero] at one; exact absurd one (by decide)
  have low : Lower c.p.ram d.p.ram := ⟨eB, e _ (by simp), by rw [e 0xCE (by simp)]; exact UInt8.le_refl _⟩
  refine ⟨h', fun (y : UInt16 × VS) hy => ?_, fun a ha => (e a (by simp [ha])).trans (x.base a ha), H.same fun a ha => (e a (by simp [ha])).trans (x.held a ha),
    (e _ (by simp)).trans x.turn, x.edge_goes f m z w lo hi ((e _ (by simp)).trans x.eight.1) (fun _ => x.edge_rove f m z r8 v low (fun one => by rw [zero] at one; exact absurd one (by decide))
      ⟨fun one => no one, by rw [eB, zero]; decide⟩ pu (.inl (e _ (by simp))) (fun a ha => e a (by simp [ha])) fun _ one => no one) pu (fun a ha => e a ?_) (fun k hk g => ?_)
      (fun a ha => e a (by simp [ha])) b1⟩
  · rw [e y.1 (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem hy))))))]
    exact b y (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hy))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; rcases ha with rfl | rfl | rfl <;> simp
  · exact Falling.Untouched.downed hk (fun a ha => e a (by simp [show a ∈ allKept.held from List.mem_append_left _ ha])) g

/-- **Short of the pole**: `short_end` says that he does not hold anything at the end. -/
theorem Strides.edge_short (hn : n ≤ 401) (x : Strides r s c) (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (w : Rested r) (H : Herd n n r) (v : Rove r)
    (over : Overhead c.p.ram) (soled : Soled c.p.ram) (lo : begin_ ≤ placeR r) (hi : placeR r < 1047936) (p : Short c.p.ram) :
    Thru late.spec V c (late.Ran (fun r r' => Roved n r r' ∨ RovedRimA n r r') r) := by
  let P : Ram → Ram → Prop := fun r r' => (Roved n r r' ∨ RovedRimA n r r') ∨ r' 0x0E = 4 ∨ r' 0x0E = 5
  have one : Thru late.spec V c (late.Ran P r) := by
    refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have piped (e : d.p.ram 0x0E = 3 ∨ d.p.ram 0x0E = 6) : Thru late.spec V d (late.Ran P r) :=
      (else_half (by omega) (e.imp id .inr) h b Hd rfl).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi),
        .inl (.inl (leaving_rove e R.rel.1 R.rel.2))⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · exact (AtE.ends hn ⟨h, b, sr, Hd, (Collided.fast C e _ (by decide)).trans x.turn, x.edge_walk f m z r8 w v lo hi p C e (W e).1 (W e).2⟩).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, R.same, .inl R.rel⟩
    · exact piped (.inl e)
    · exact piped (.inr e)
    · refine (else_half (by omega) (.inr (.inl rfl)) h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, w | ⟨w, _⟩⟩ := R.rel
      · exact .inl (.inl (.hurt Hr w.1))
      · exact .inr (w.imp id And.right)
  refine (Thru.both one (short_end x.here x.stack x.steer x.falls.state p) (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ k => k.1)).mono
    fun c' ⟨R, _, o⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  exact R.rel.resolve_right fun k => k.elim o.ne.1 o.ne.2

/-! ## The tick -/

/-- **One tick, for a Mario of any size, anywhere on the screen**, from pixel 3009.5 to 3162. `ways` is what is asked of the map in front of the collision. -/
theorem edge_rover (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := fun r r' => Roved n r r' ∨ RovedRimA n r r') E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H v e8 z7 z lo hi ways w two
    refine (stride_wide rest_follows h' hf two m f.toFitW e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl⟩
    · exact Thru.here k.1.here.bad (k.1.mem.quiet late_limits) ⟨k.1.here, k.1.flags, k.1.mem, k.1.two, k.1.saved, .inl (.paused k.1.same k.2)⟩
    have wh := f.moved m z x.steered x.moved
    by_cases p : AtPost c1.p.ram
    · exact (x.edge_post f m z e8 w H v lo hi p).bind fun c2 M => Thru.drop (M.ends hn)
    by_cases zero : c1.p.ram 0xB5 = 0
    · exact Thru.drop ((x.edge_sky f m z e8 w H v lo (by omega) zero).bind fun c2 M => M.ends hn)
    have one := (byte_two (f.low_page m x.steered.same e8 x.moved)).resolve_left zero
    have l : placeR c1.p.ram < 802816 := by
      rcases (by omega : placeR c1.p.ram < 802816 ∨ 802816 ≤ placeR c1.p.ram) with l | l
      · exact l
      · exact absurd ⟨⟨l, by omega⟩, one⟩ p
    obtain ⟨a, b⟩ := ways _ kl wh.1 wh.2
    exact Thru.drop (x.edge_short hn f m z e8 w H v a b lo (by omega) ⟨by omega, l⟩)
  refine ⟨t.1, fun k c' x => ?_⟩
  obtain ⟨one, y⟩ := t.2 k c' x
  have S' : c'.p.ram 0x0E = 8 → Falling.Sound c'.p.ram := fun e' =>
    ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else (by omega : n ≤ 5000) E S H).2 k c' x).2.ram.2.2.resolve_right fun k => k e'
  refine ⟨one, { y with ram := y.ram.1 }, ?_⟩
  rcases y.ram.2 with g | g
  · refine .inl ?_
    cases g with
    | paused same nine =>
      have sm := of_all same
      exact .paused (S' ((sm _ (by decide)).trans S.play.1)) (v.alike sm.alike) sm nine
    | goes rove herd turn does low high => exact .goes (S' does) (rove (S' does).aloft.toAiry) herd turn low high
    | hurt a b => exact .hurt a b
    | leaves a b => exact .leaves a b
    | grabs a b d => exact .grabs a b d
  · exact .inr ⟨S' g.does, g.rove (S' g.does).aloft.toAiry, g.herd, g.turn, g.low, g.rim⟩

/-- From pixel 3090 on there is no `Rims`. -/
theorem Rims.left (f : FitE c.p.ram) (h : Rims n c c') : placeR c.p.ram < clear := by
  refine Int.not_le.1 fun k => ?_
  have := f.gap k; have := h.rim.1; omega

/-- What `edge_rover` asks of the map, from the map as it is carried. -/
theorem edge_ways (f : FitE c.p.ram) (M : Mapping c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast) :
    ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → Overhead q ∧ Soled q := by
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  have scr := M.screen
  have d := f.dist
  have px := Wide.place_px c.p.ram
  rw [← screen_left] at px
  refine fun q e a b => ⟨M.overhead_on e f.shown (by omega) w (by omega) (by omega), (M.soled_on (fun a ha => e a ?_) (by omega) (by omega) fun _ _ => by omega).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

/-- **`edge_rover` with the map as it is carried** (`Mapping`): `rover_near` for anyone on the screen. -/
theorem edge_rover_near (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitE c.p.ram) (H : Herd n n c.p.ram) (v : Rove c.p.ram)
    (M : Mapping c.p.ram) (lo : begin_ ≤ placeR c.p.ram) (hi : placeR c.p.ram < mast) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ (NextR n c c' ∨ Rims n c c') :=
  edge_rover hn E S f H v lo hi (edge_ways f M lo hi)

#print axioms edge_rover
#print axioms edge_rover_near
#print axioms Rims.left
end Smb.Level.Surface.Steer
