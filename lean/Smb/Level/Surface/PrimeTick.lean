import Smb.Level.Surface.PrimeFit
import Smb.Level.Surface.PerchState
import Smb.Level.Surface.PulledTick
import Smb.Level.Surface.SoledNear
import Smb.Level.Surface.BriskLow

/-!
# One tick of a Mario in control with a jump that waits

Control can come back while a jump that he started on the floor has not moved him yet (`Soon.Primed`: `$CE` = `$B0`, `$1D` = 1). `Rove` is false there. The first frame in which his routine runs moves him up by 4 or 5 pixels:

* `primed_goes_up`: his height and speed are those of a jump's first frame.
* `Strides.prime_nearly` and `Nearly.rove`: `Rove` behind the frame. `Went.onward` and `Onward.coming`: `Coming`. `Went.primed`: `Arc` and the gravities, whatever `Arc` was before; the jump starts at the floor, so it stays below `$CE` = 8.
* `primed_tick`: the tick, left of pixel 3040. `ways` as in `edge_tick`. `primed_seen`: with the map as it is carried.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Level.Surface.Falling (Collided Downed Overhead Soled Airy restRows Unsped Strike Lower headRows brows soles)
open Smb.Level.Surface.Hits (After)
open Smb.Level.Surface.Round (Sane)
open Smb.Level.Surface.Skies (High Slow)
open Smb.Level.Surface.Arcs (Arc Went stride_primed clear_primed went_by drop_one)
open Smb.Bound.SpeedLink (hc)
open Smb.Bound.Opening33 (readX)

variable {r r' s q e : Ram} {c c' d : Plan.Core} {n : Nat}

/-- Pixel 3040, the end of the stairs. He is left of pixel 3028 (`Raised.wakes`). -/
local notation "stairs" => (778240 : Int)
/-- Pixel 3020, as in `Lifted`. -/
local notation "stomped" => (773120 : Int)

/-! ## His routine -/

/-- What a jump's first movement leaves. -/
structure Springs (a : AirS) : Prop where
  low : 0xAB00 ≤ a.p
  high : a.p < 0xB000
  up : 0xFB00 ≤ a.w
  lifts : a ∈ Soon.lifts
  pulls : (a.g, a.d) ∈ FrontOf.pulls
  mono : a.g ≤ a.d
  strong : FrontOf.Strong a

private theorem spring_table : ((List.range 256).all fun k => let a := airMove (leap 0xB000 k.toUInt8) false
    decide (0xAB00 ≤ a.p) && decide (a.p < 0xB000) && decide (0xFB00 ≤ a.w) && Soon.lifts.contains a && FrontOf.pulls.contains (a.g, a.d) && decide (a.g ≤ a.d)) = true := by native_decide

theorem springs (xa : UInt8) : Springs (airMove (leap 0xB000 xa) false) := by
  have t := List.all_eq_true.1 spring_table xa.toNat (List.mem_range.2 xa.toNat_lt)
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at t
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at t
  exact ⟨t.1.1.1.1.1, t.1.1.1.1.2, t.1.1.1.2, t.1.1.2, t.1.2, t.2, (FrontOf.Strong.leap (by decide) (by decide) (by decide) xa).1⟩

private theorem page_stays {c m h c' m' : UInt8} (l : 0xB000 ≤ cat c m) (u : cat c m < 0xB100) (n : Near24 (high24 1 c m) (high24 h c' m')) : h = 1 := by
  unfold Near24 high24 at n; unfold cat at l u; bv_decide

/-- **His routine with a jump that waits.** -/
theorem primed_goes_up (P : Primed r) (one : r 0xB5 = 1) (d : Fall.Dry r) (e8 : r 0x0E = 8) (f : Fall.Falls r) (mv : AgreeM q (moveRam r)) : q 0xB5 = 1 ∧ Springs (airOf q) := by
  have a : airOf q = airOf (moveRam r) := airOf_congr fun i hi => mv i (by revert i; decide)
  constructor
  · have b := page_tall (c := r 0xCE) (m := r 0x416) (h := r 0xB5) (by rw [one]; decide)
    have near := tall_move d e8 f.state (vok_byte f.speed) (UInt32.le_trans (by decide) b.1) (UInt32.le_trans b.2 (by decide))
    rw [← show tall q = tall (moveRam r) from tall_congr fun i hi => mv i (by revert i; decide)] at near
    unfold tall at near
    rw [one] at near
    have p : cat (r 0xCE) (r 0x416) = 0xB000 := P.word
    exact page_stays (by rw [p]; decide) (by rw [p]; decide) near
  · obtain ⟨xa, x⟩ := P.air
    rw [a, primed_goes d (by rw [e8]; decide) P, x]; exact springs xa

/-! ## `Rove` behind the frame -/

/-- `Rove` but for the place of a stomp. -/
structure Nearly (r : Ram) : Prop where
  grounded : r 0xB5 = 1 → Grounded r
  page : r 0xB5 ≤ 1
  sane : Sane (readX r)
  rises : Rising r → airOf r ∈ Soon.lifts ∨ r 0x9F = 0xFC ∧ Soar 0 (airOf r)

section
variable (x : Strides r s c) (f : FitP r) (m : late.Mem r) (z : r 0x70B = 0)
include x f m z

/-- `Strides.edge_place`. -/
theorem Strides.prime_place (hi : placeR r < stairs) (C : Collided c.p.ram e) (e8 : e 0x0E = 8) (D : Drift e r') :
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

/-- **`Rove` behind the frame** but for the place of a stomp. -/
theorem Strides.prime_nearly (r8 : r 0x0E = 8) (one : q 0xB5 = 1) (eq : q = c.p.ram) (T : Springs (airOf q)) (sane : Sane (readX r)) (hi : placeR r < stairs) (C : Collided c.p.ram e) (e8 : e 0x0E = 8)
    (U : Unsped c.p.ram e) (g8 : r' 0x0E = 8) (A : After e r') (D : Drift e r') : Nearly r' := by
  subst eq
  have h := x.steered.same
  have B := Collided.beside C e8
  have rest := after_rest A g8
  have b : r' 0xB5 = 1 := (rest _ (by decide)).trans (B.1.1.trans one)
  -- he is above the floor
  have low : (airOf r').p < 0xB000 := by
    refine UInt16.lt_of_le_of_lt ?_ T.high
    show cat (r' 0xCE) (r' 0x416) ≤ cat (c.p.ram 0xCE) (c.p.ram 0x416)
    rw [rest 0xCE (by decide), rest 0x416 (by decide), B.1.2.1]; exact cat_mono _ _ _ B.1.2.2
  have hy : c.p.ram 0xCE < 0xB5 := by
    have := T.high
    have this : cat (c.p.ram 0xCE) (c.p.ram 0x416) < 0xB000 := this
    unfold cat at this; generalize c.p.ram 0xCE = u at *; generalize c.p.ram 0x416 = v at *; bv_decide
  have dr := Falling.Collided.drops C e8
  have v5 : r' 0x57 = c.p.ram 0x57 ∨ r' 0x57 = 0 := by
    rcases D.speed with k | k
    · rw [k]; exact aside_speed B.2
    · exact .inr k
  have sn := sane_kept (f.sane m h r8 x.moved (by rw [show readX s = readX r from h.readX]; exact sane)) v5 fun i hi => (D.own i (by revert i; decide)).trans (aside_five B.2 i hi)
  have stomp {v : UInt8} (S : Hits.Stomped v e r') : airOf r' ∈ Soon.lifts ∨ r' 0x9F = 0xFC ∧ Soar 0 (airOf r') := by
    refine .inr ⟨S.up, .start ?_ low ?_⟩
    · show 0xFC00 ≤ cat (r' 0x9F) (r' 0x433) ∧ cat (r' 0x9F) (r' 0x433) ≤ 0xFCFF
      rw [S.up]; generalize r' 0x433 = v; unfold cat; constructor <;> bv_decide
    · show r' 0x709 ≤ r' 0x70A
      rw [S.rest 0x709 (by decide), S.rest 0x70A (by decide), dr.pull.1, dr.pull.2]; exact T.mono
  refine ⟨fun _ => ⟨fun _ => low, fun _ => UInt16.lt_trans low (by decide)⟩, by rw [b]; decide, sn, fun up => ?_⟩
  rcases A with o | p | S | ⟨S, _⟩
  · exact absurd g8 o.ne
  · have v (i : UInt16) (hi : i ∈ (0x1D : UInt16) :: Falling.vert) := p i (by revert i; decide)
    have ae : airOf r' = airOf e := airOf_congr fun i hi => v i (by revert i; decide)
    refine .inl ?_
    rw [ae, U one hy (by unfold Rising at up ⊢; rwa [ae, v 0x1D (by decide)] at up)]; exact T.lifts
  · exact stomp S
  · exact stomp S
end

/-! ## `Arc` behind it -/

/-- **From the floor nobody jumps above `$CE` = 8.** -/
theorem Went.primed (one : q 0xB5 = 1) (T : Springs (airOf q)) (G : Went n q e r') (hi : placeR q < 815872) : Arc (n + 1) r' ∧ Jumped r' := by
  have k := G.bends.kept
  have cells : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x709, 0x70A, 0x1D, 0x433] : List UInt16), r' i = e i := fun i hi => by
    rcases G.meets with a | ⟨S, _, _⟩
    · exact a i (by revert i; decide)
    · exact S.rest i (by revert i; decide)
  have g' : r' 0x709 = q 0x709 := (cells _ (by decide)).trans k.2.2.1
  have d' : r' 0x70A = q 0x70A := (cells _ (by decide)).trans k.2.2.2
  have b' : r' 0xB5 = 1 := (cells _ (by decide)).trans (k.1.trans one)
  have pl : (q 0x709, q 0x70A) ∈ FrontOf.pulls := T.pulls
  have pp : (0x1E : UInt8) ≤ q 0x709 ∧ (0x60 : UInt8) ≤ q 0x70A := (by decide : ∀ p ∈ FrontOf.pulls, (0x1E : UInt8) ≤ p.1 ∧ (0x60 : UInt8) ≤ p.2) _ pl
  have up : 0xFB ≤ q 0x9F := by
    have : 0xFB00 ≤ cat (q 0x9F) (q 0x433) := T.up
    rwa [Skies.cat_fb] at this
  have speed : 0xFB ≤ r' 0x9F ∨ r' 0x9F < 0x80 := by
    rcases G.meets with a | ⟨S, _, _⟩
    · rw [a 0x9F (by decide)]
      rcases G.bends.how with ⟨_, v, _⟩ | ⟨_, v⟩
      · rw [v]; exact .inl up
      · exact v.imp (fun v => UInt8.le_trans (by decide) v) id
    · rw [S.up]; exact .inl (by decide)
  have K' : High r' := by
    refine Slow.high ⟨⟨by rw [d']; exact UInt8.le_trans (by decide) pp.2, .inl (by rw [g']; exact pp.1)⟩, speed⟩ (by rw [b']; decide) ?_
    have := UInt32.le_iff_toNat_le.1 (show 0x810000 ≤ tall r' by unfold tall high24; rw [b']; bv_decide)
    exact this
  have low : 0xAB00 ≤ Arcs.drop q := by
    rw [drop_one one]; have : (0xAB00 : UInt16).toNat ≤ (cat (q 0xCE) (q 0x416)).toNat := UInt16.le_iff_toNat_le.1 T.low
    rw [show (0xAB00 : UInt16).toNat = 0xAB00 from rfl] at this; omega
  have v := Arcs.fast_up (q := q) (a := 0xFB) (.inl up) (by decide)
  rw [show (0xFB : UInt8).toNat = 251 from rfl] at v
  have ce : 0xAB ≤ q 0xCE := by
    have : 0xAB00 ≤ cat (q 0xCE) (q 0x416) := T.low
    unfold cat at this; generalize q 0xCE = u at *; generalize q 0x416 = v at *; bv_decide
  refine ⟨(Arcs.settle (.inl (Arcs.Calm.of 1280 (by omega) (by omega) (by omega))) K' ?_ (by rw [one]; decide) G (fun F => ?_) hi).1, by unfold Jumped; rw [g', d']; exact pl⟩
  · have := UInt8.le_iff_toNat_le.1 pp.2; simp only [show (0x60 : UInt8).toNat = 96 from rfl] at this; omega
  · refine absurd F ?_
    rintro (z | ⟨_, b⟩ | ⟨_, b⟩)
    · rw [one] at z; exact absurd z (by decide)
    · rcases b with b | b
      · exact absurd (UInt8.lt_of_le_of_lt ce b.1) (by decide)
      · exact absurd (UInt8.lt_of_le_of_lt ce b.2.1) (by decide)
    · exact absurd (UInt8.lt_of_le_of_lt ce b) (by decide)

/-- A goomba that he stomps is left of pixel 3006.5. -/
theorem stomp_place (G : Drift e r') (early : 2 * Push.px e < 5612 + n) (hn : n ≤ 401) : placeR r' < stomped := by
  rw [place_drift G, px_place]; have := (e 0x400).toNat_lt; omega

theorem Nearly.rove (N : Nearly r') (T : Springs (airOf q)) (G : Went n q e r') (hn : n ≤ 401) (hi : placeR r' < 806400) : Rove r' := by
  refine ⟨N.grounded, N.page, fun _ up => ?_, N.sane, fun _ far => absurd far (by omega)⟩
  rcases N.rises up with l | ⟨v, so⟩
  · exact .inl l
  rcases G.meets with a | ⟨_, early, _⟩
  · -- without a stomp he has the jump's own speed
    have k := G.bends.kept
    rw [a _ (by decide)] at v
    rcases G.bends.how with ⟨y, w, f⟩ | ⟨_, w⟩
    · refine .inl ?_
      rw [show airOf r' = airOf q from airOf_congr fun i hi => (a i (by revert i; decide)).trans (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact y
        · exact k.2.1
        · exact w
        · exact f
        · exact k.2.2.1
        · exact k.2.2.2)]
      exact T.lifts
    · rw [v] at w; exact absurd w (by decide)
  · exact .inr ⟨0, by have := stomp_place G.drift early hn; omega, so⟩

/-- **Where the jump goes from here**: as it began, or he has stomped a goomba, or he has bumped his head and is low. -/
inductive Onward (r : Ram) : Prop
  | same (s : FrontOf.Strong (airOf r))
  | left (p : placeR r < stomped)
  | low (p : 0xA000 ≤ (airOf r).p) (w : 0xFE00 ≤ (airOf r).w ∨ (airOf r).w < 0x8000)

theorem Went.onward (T : Springs (airOf q)) (G : Went n q e r') (hn : n ≤ 401) : Onward r' := by
  rcases G.meets with a | ⟨_, early, _⟩
  · have k := G.bends.kept
    have ae : airOf r' = airOf e := airOf_congr fun i hi => a i (by revert i; decide)
    rcases G.bends.how with ⟨y, v, f⟩ | ⟨y, v⟩
    · have : airOf e = airOf q := airOf_congr fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact y
        · exact k.2.1
        · exact v
        · exact f
        · exact k.2.2.1
        · exact k.2.2.2
      exact .same (by rw [ae, this]; exact T.strong)
    · have l : 0xAB00 ≤ cat (q 0xCE) (q 0x416) := T.low
      refine .low ?_ ?_ <;> rw [ae]
      · show 0xA000 ≤ cat (e 0xCE) (e 0x416)
        rcases y with y | y <;> rw [y] <;> (unfold cat at l ⊢; generalize q 0xCE = u at *; generalize q 0x416 = w at *; generalize e 0x416 = z at *; bv_decide)
      · show 0xFE00 ≤ cat (e 0x9F) (e 0x433) ∨ cat (e 0x9F) (e 0x433) < 0x8000
        unfold cat; generalize e 0x9F = u at *; generalize e 0x433 = w at *; bv_decide
  · exact .left (stomp_place G.drift early hn)

private theorem lands_low : FrontOf.lands 40 0xA000 (-512) = true := by decide +kernel

/-- **`Coming` from there**: whatever stopped the jump, he is on the floor 40 frames later. -/
theorem Onward.coming (O : Onward r) (A : Airy r) (R : Rove r) (j : Jumped r) (hi : placeR r < 779136) : Coming r := by
  cases O with
  | left p => exact coming_low A R j (by omega)
  | same s => exact coming_of A j (fun _ _ st => .inl (.strong st s)) fun _ _ _ _ _ => .inl (by omega)
  | low p w =>
    refine coming_of A j (fun one _ st => .inr ⟨st, 40, FrontOf.lands_within (a := airOf r) lands_low j ?_ ?_ ((R.grounded one).air st), by omega⟩) fun _ _ _ _ _ => .inl (by omega)
    · have := UInt16.le_iff_toNat_le.1 p; rw [show (0xA000 : UInt16).toNat = 0xA000 from rfl] at this; omega
    · rcases w with w | w
      · have := UInt16.le_iff_toNat_le.1 w
        rw [show (0xFE00 : UInt16).toNat = 65024 from rfl] at this
        rw [(FrontOf.sw_up (UInt16.le_trans (by decide) w)).1]; omega
      · rw [(FrontOf.sw_dn w).1]; omega

/-! ## The frame -/

/-- **How a frame ends** that begins with a jump that waits. -/
inductive SpringFrame (n : Nat) (r r' : Ram) : Prop
  | paused (same : ∀ a ∈ all, r' a = r a)
  | goes (rove : Rove r') (on : Onward r') (arc : Arc (n + 1) r') (jumped : Jumped r') (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 8) (high : placeR r' ≤ placeR r + 640 ∨ Rimmed r r')
  | hurt (herd : Herd (n + 1) (n + 1) r') (out : Hits.Out r')
  | leaves (herd : Herd (n + 1) (n + 1) r') (does : r' 0x0E = 3 ∨ r' 0x0E = 6)
  | holds (does : r' 0x0E = 4 ∨ r' 0x0E = 5)

/-- **From the collision to the end of the frame.** -/
theorem Strides.prime (hn : n ≤ 401) (x : Strides r s c) (f : FitP r) (m : late.Mem r) (z : r 0x70B = 0) (r8 : r 0x0E = 8) (P : Primed r) (one : r 0xB5 = 1) (sane : Sane (readX r)) (w : Rested r) (H : Herd n n r)
    (un : Unseen c.p.ram) (over : Overhead c.p.ram) (soled : Soled c.p.ram) (hi : placeR r < stairs) : Thru late.spec V c (late.Ran (SpringFrame n) r) := by
  have mo := f.moved m z x.steered x.moved
  have lo : 4096 ≤ placeR c.p.ram := by have := f.right_of m z x.steered x.moved; have := f.low; omega
  have h := x.steered.same
  have Ps : Primed s := by
    refine ⟨(h _ (by decide)).trans P.up, by rw [h.airOf]; exact P.air, ?_, ?_⟩
    · rw [h 0x708 (by decide), h 0xCE (by decide)]; exact P.origin
    · rw [h 0x706 (by decide)]; exact P.gap
  obtain ⟨o1, T⟩ := primed_goes_up Ps ((h _ (by decide)).trans one) (h.dry (mem_dry m).1) ((h _ (by decide)).trans r8) (f.falls h) x.moved.agree
  have arcs := went_by (by omega) x (fun sc e8 b far => clear_primed f m z x.steered x.moved x.box sc e8 b (by omega) (by omega) far) w H un (by omega) (by omega)
  let R1 : Ram → Ram → Prop := fun r r' => (r' 0x0E = 8 ∧ Nearly r' ∧ Herd (n + 1) (n + 1) r' ∧ (placeR r' ≤ placeR r + 640 ∨ Rimmed r r')) ∨ r' 0x0E ≠ 8 ∧ SpringFrame n r r'
  have roves : Thru late.spec V c (late.Ran R1 r) := by
    refine (both_foes Falling.run_checked x.here (behind_of x.stack x.steer) over soled x.falls.state).bind fun d ⟨⟨h, b, sv, C⟩, W⟩ => ?_
    have sr (i : UInt16) (hi : i ∈ saved) : d.p.ram i = r i := (sv i hi).trans (x.base i hi)
    have Hd := C.herd (H.same x.held)
    have gone {u : UInt8} (hu : u = 3 ∨ u = 4 ∨ u = 6) (e : d.p.ram 0x0E = u) : Thru late.spec V d (late.Ran R1 r) := by
      refine (else_half (by omega) hu h b Hd e).mono fun _ R => ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), .inr ?_⟩
      obtain ⟨Hr, o | ⟨o | ⟨_, o⟩, _⟩⟩ := R.rel
      · exact ⟨o.1.ne, .hurt Hr o.1⟩
      · rcases hu with rfl | rfl | rfl
        · exact ⟨by rw [o]; decide, .leaves Hr (.inl o)⟩
        · exact ⟨by rw [o]; decide, .holds (.inl o)⟩
        · exact ⟨by rw [o]; decide, .leaves Hr (.inr o)⟩
      · exact ⟨by rw [o]; decide, .holds (.inr o)⟩
    rcases Collided.mode C x.eight.1 with e | e | e | e
    · have two := Collided.two C e
      have fast := Collided.fast C e
      have w8 : Armed d.p.ram := armed_of w ((two _ (by simp)).trans x.stomp) fun k hk g => (Falling.Collided.untouched C).downed hk (x.downed hk g)
      refine (half_wide (by omega) (by omega) h b Hd e ((two _ (by simp)).trans x.eight.2) ((fast _ (by decide)).trans x.free) w8).mono fun _ R =>
        ⟨R.here, R.flags, R.mem, R.two, fun i hi => (R.same i hi).trans (sr i hi), ?_⟩
      obtain ⟨Hr, nine, o | ⟨g8, A, D⟩⟩ := R.rel
      · exact .inr ⟨o.ne, .hurt Hr o⟩
      · exact .inl ⟨g8, x.prime_nearly f m z r8 o1 rfl T sane hi C e (W e).2 g8 A D, Hr, (x.prime_place f m z hi C e D).2⟩
    · exact gone (.inl rfl) e
    · exact gone (.inr (.inr rfl)) e
    · exact gone (.inr (.inl rfl)) e
  refine (Thru.both roves arcs (List.mem_singleton.2 rfl) (fun _ R => R.here.pc) (fun _ R => R.here.pc)).mono fun c' ⟨R, S⟩ => ⟨R.here, R.flags, R.mem, R.two, R.same, ?_⟩
  rcases R.rel with ⟨e8, rv, Hr, g⟩ | ⟨_, k⟩
  · obtain ⟨e, G⟩ := S.rel e8
    obtain ⟨A, J⟩ := Went.primed o1 T G (by omega)
    have near : placeR c'.p.ram < 779136 := g.elim (fun g => by omega) fun g => by have := g.most; omega
    exact .goes (rv.rove T G hn (by omega)) (Went.onward T G hn) A J Hr e8 g
  · exact k

/-- **How a tick ends** that begins with a jump that waits. -/
inductive Springing (n : Nat) (c c' : Plan.Core) : Prop
  | paused (sound : Falling.Sound c'.p.ram) (same : Same c.p.ram c'.p.ram)
  | goes (sound : Falling.Sound c'.p.ram) (rove : Rove c'.p.ram) (coming : Coming c'.p.ram) (arc : Arc (n + 1) c'.p.ram) (jumped : Jumped c'.p.ram) (herd : Herd (n + 1) (n + 1) c'.p.ram)
      (high : placeR c'.p.ram ≤ placeR c.p.ram + 640 ∨ Rimmed c.p.ram c'.p.ram)
  | hurt (herd : Herd (n + 1) (n + 1) c'.p.ram) (out : Hits.Out c'.p.ram)
  | leaves (does : c'.p.ram 0x0E = 3 ∨ c'.p.ram 0x0E = 6)
  | holds (does : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5)

/-- **One tick with a jump that waits**, for a Mario of any size, anywhere on the screen, left of pixel 3040. -/
theorem primed_tick (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitP c.p.ram) (H : Herd n n c.p.ram) (P : Primed c.p.ram) (one : c.p.ram 0xB5 = 1)
    (sane : Sane (readX c.p.ram)) (hi : placeR c.p.ram < stairs)
    (ways : ∀ q : Ram, (∀ a ∈ restRows, q a = c.p.ram a) → placeR c.p.ram ≤ placeR q + 640 → placeR q ≤ placeR c.p.ram + 640 → 256 * ((hc c.p.ram).L.toNat : Int) ≤ placeR q →
      Overhead q ∧ Soled q) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Springing n c c' := by
  have m := E.ram.mem
  obtain ⟨e8, z7, z⟩ := S.play
  have t := late_tick (R := SpringFrame n) E fun d h' hf e => by
    have w := S.quiet
    have two := E.ram.two
    rw [← e] at m f H P one sane e8 z7 z hi ways w two
    refine (stride_primed rest_follows h' hf two m f e8 z z7).bind fun c1 k => ?_
    rcases k with k | ⟨s, x, kl, un⟩
    · exact Thru.here k.here.bad (k.mem.quiet late_limits) ⟨k.here, k.flags, k.mem, k.two, k.saved, .paused k.same⟩
    have wh := f.moved m z x.steered x.moved
    obtain ⟨a, b⟩ := ways _ kl wh.1 wh.2 (f.right_of m z x.steered x.moved)
    exact Thru.drop (x.prime hn f m z e8 P one sane w H un a b hi)
  refine ⟨t.1, fun k c' x => ?_⟩
  obtain ⟨o, y⟩ := t.2 k c' x
  have S' : c'.p.ram 0x0E = 8 → Falling.Sound c'.p.ram := fun e' =>
    ((Falling.sound_frame Falling.run_checked Falling.later Falling.later_else (by omega) E S H).2 k c' x).2.ram.2.2.resolve_right fun k => k e'
  refine ⟨o, { y with ram := y.ram.1 }, ?_⟩
  cases y.ram.2 with
  | paused same =>
    have sm := of_all same
    exact .paused (S' ((sm _ (by decide)).trans S.play.1)) sm
  | goes rove on arc jumped herd does high =>
    exact .goes (S' does) rove (on.coming (S' does).aloft.toAiry rove jumped (high.elim (fun g => by omega) fun g => by have := g.most; omega)) arc jumped herd high
  | hurt a b => exact .hurt a b
  | leaves _ b => exact .leaves b
  | holds b => exact .holds b

open Stride in
/-- **The same with the map as it is carried**: `edge_seen` for a jump that waits. -/
theorem primed_seen (hn : n ≤ 401) (E : Entry late.Between c) (S : Falling.Sound c.p.ram) (f : FitP c.p.ram) (H : Herd n n c.p.ram) (P : Primed c.p.ram) (one : c.p.ram 0xB5 = 1)
    (sane : Sane (readX c.p.ram)) (M : Mapping c.p.ram) (hi : placeR c.p.ram < stairs) :
    Safe oneOne c ∧ ∀ m c', Tick oneOne c m c' → m = 1 ∧ Entry late.Between c' ∧ Springing n c c' := by
  have scr := M.screen
  have w := UInt16.lt_iff_toNat_lt.1 f.world
  rw [← screen_left] at w
  have near := (shown_right f.shown (by omega) w).2
  rw [place_split] at near
  have sub := (c.p.ram 0x400).toNat_lt
  refine primed_tick hn E S f H P one sane hi fun q e a b l => ⟨M.overhead_on e f.shown (by omega) w (by omega) (by omega),
    (M.soled_near (fun a ha => e a ?_) (by rw [← screen_left] at l; omega) (by omega) (by unfold placeR at b ⊢; omega)).1⟩
  simp only [lows, restRows, headRows, brows, soles, List.mem_append] at ha ⊢
  exact ha.elim (fun h => .inl (h.elim (fun h => .inl (.inr h)) .inr)) .inr

#print axioms primed_tick
#print axioms primed_seen
end Smb.Level.Surface.Steer
