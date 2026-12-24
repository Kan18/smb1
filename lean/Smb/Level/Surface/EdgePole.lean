import Smb.Level.Surface.EdgeFar
import Smb.Level.Surface.HeldStep
import Smb.Level.Play.RightEdge

/-!
# His routine near the pole, also at the right edge of the screen

`FitE`: `FitW` with the map by the pole (as `Fit8`), and that from pixel 3090 on he is 4 pixels or more from the screen's left edge (`Whole.gap_left` gives that).

* `takes_at`: his routine is a step `Round.Takes`: his speed moves him, or the right edge has held him.
* `FitE.site`: at the pole's columns the collision is the one that is known. `FitE.right`: he is right of the goombas, with the box of this frame.
* `Strolls.lifted_on`: how he may rise behind the frame, at any place, with the gain of `FitW.gain`.
-/
/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3020, as in `Lifted`: he is left of it behind the last stomp. -/
local notation "stomped" => 773120
/-- Pixel 3090: from here on he is not at the screen's left edge, which is at pixel 3086 or less. -/
local notation "clear" => 791040
/-- Pixel 3133.5: from here on the map by the pole is there. -/
local notation "mapped" => 802176

namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface Smb.Level.Stride
open Smb.Level.Surface.Falling (Airy Lower Unsped)
open Smb.Bound.SpeedLink (HC hc speedOk pos16)
open Smb.Bound.SpeedPlay (mvC scC)
open Smb.Bound.Opening33 (X stopped readX source raw)
open Smb.Exec.PoleBase (sv)

variable {r q e : Ram}

/-- **His height behind the routine**: at most 4 pixels into the floor, and there on his way down. -/
theorem Strolls.sinks (sink : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) :
    (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) := by
  have M := sink.mid
  generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
  have g : Rides (Soon.mid r) x x := {
    sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := ⟨rfl, rfl, UInt8.le_refl _⟩
    rises := .inl fun _ _ _ => rfl }
  obtain ⟨_, t⟩ := g.tread
  have k := t.sinks (mid_grounded h) ((M.vert _ (by decide)).trans one)
  rwa [show airOf x = airOf q from airOf_congr fun i hi => M.vert i (by revert i; decide)] at k

/-- **How he may rise behind the frame without a stomp**, at any place. -/
theorem Strolls.lifted_on (sink : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (low : Lower q e) (U : Unsped q e)
    (h : r 0xB5 = 1 → Grounded r) (L : Lifted r) (gain : ∀ j : Nat, placeR r < stomped + 640 * j → placeR e < stomped + 640 * (j + 1 : Nat)) : Lifted e := by
  intro one' up
  have one : q 0xB5 = 1 := low.1.symm.trans one'
  have M := sink.mid
  have deep := (Strolls.sinks sink moves air h one).1
  generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
  have ax : airOf x = airOf q := airOf_congr fun i hi => M.vert i (by revert i; decide)
  have o1 : x 0xB5 = 1 := (M.vert _ (by decide)).trans one
  have g : Rides (Soon.mid r) x x := {
    sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := ⟨rfl, rfl, UInt8.le_refl _⟩
    rises := .inl fun _ _ _ => rfl }
  have ea : airOf e = airOf q := U one (UInt8.lt_of_le_of_lt (cat_b5 _ _ deep) (by decide)) up
  have hu := up.2
  rw [ea, ← ax] at hu ⊢
  rcases g.comes (mid_grounded h) o1 hu.1 hu.2 with k | ⟨up0, hi, way⟩
  · exact .inl k
  · have one0 : r 0xB5 = 1 := (mid_off r _ (by decide)).symm.trans (g.shown o1 hu.2)
    have up1 : Rising r := by unfold Rising at up0 ⊢; rwa [mid_air, mid_off r _ (by decide)] at up0
    rw [mid_air] at hi way
    rcases L one0 up1 with k | ⟨j, p, k⟩
    · exact .inl (lifts_next k up1.2.1 hi way hu.2)
    · exact .inr ⟨j + 1, gain j p, k.next up1.2.2 up1.2.1 hi way hu.1⟩

/-- **His routine without the screen**: his height is what it leaves, and his speed would be `speed r`. -/
theorem treads_raw (M : Strolls r) (a : AgreeM q (moveRam r)) (up : q 0xB5 = 1) :
    Round.Treads (footOf r) (readX (raw (source r))) (placeR r + 16 * sv (speed r)) (airOf q) := by
  have e3 : airOf q = airOf (moveRam r) := airOf_congr fun i hi => a i (by revert i; decide)
  obtain ⟨c490, c74E, c0E, c783, c0A, c0C, cg, _⟩ := source_cells r M.engine
  have step := Smb.Bound.Opening33.read_raw (source r)
  rw [Stride.source_x, c74E, c0E, M.engine, c490] at step
  have sp : speed r = (readX (raw (source r))).v := rfl
  have up' : moveRam r 0xB5 = 1 := (a 0xB5 (by decide)).symm.trans up
  rw [e3, sp]
  suffices k : Presses (footOf r) (r 0x490) (readX (raw (source r))) (placeR r + 16 * sv (readX (raw (source r))).v) (airOf (moveRam r)) from k.treads
  rcases air_moves M.dry M.engine M.one M.falls.state M.row up' with ⟨a, b, z⟩ | ⟨a, b, p, z⟩ | ⟨a, b, hi, z⟩
  · rw [z]
    refine .ground (sb := source r 0x6FC) (timer := source r 0x783) M.land b ?_
    rw [step, a, (cg a).2, c0A]; rfl
  · rw [z]
    exact .jump M.land c0C b (by rw [a]; decide) p step
  · exact .flight M.land c0C b (by rw [a]; exact b) hi (slow_7000 _ _ _ M.falls.speed) step z

/-- **His routine is a step `Takes`.** -/
theorem takes_at (M : Strolls r) (ed : Stride.edge (hc r) = true) (wo : (hc r).L < 0xFF00) (i : 4 ≤ (hc r).D ∧ (hc r).D ≤ 240) (a : AgreeM q (moveRam r)) (up : q 0xB5 = 1) :
    ∃ y : X, readX q = stopped y y.v ∧ Round.Takes (footOf r) y (placeR q) (airOf q) := by
  have e : footOf q = footOf (moveRam r) := congrArg Spot.foot (spot_congr fun i hi => a i (path_mcell i hi))
  have e1 : readX q = readX (moveRam r) := congrArg Foot.x e
  have e2 : placeR q = placeR (moveRam r) := congrArg Foot.p e
  have e3 : airOf q = airOf (moveRam r) := congrArg Foot.air e
  have mv := treads_raw M a up
  obtain ⟨lock, lr, h⟩ := hc_move M.dry.spring
  have ok := speed_ok M.speed
  have k := right_edge (hc r) (speed r) lock lr ok ed wo i
  simp only at k
  rw [← h] at k
  have k : (moveRam r 0x57 = speed r ∧ at32 (hc (moveRam r)) = at32 (hc r) + 16 * sv32 (speed r)) ∨ ((moveRam r 0x57 = speed r ∨ moveRam r 0x57 = 0) ∧ (hc r).P ≤ (hc (moveRam r)).P + 1 ∧ (hc (moveRam r)).P < 0xFFFF ∧
      (at32 (hc (moveRam r)) + 256 = at32 (hc r) + 16 * sv32 (speed r) ∨ at32 (hc (moveRam r)) + 512 = at32 (hc r) + 16 * sv32 (speed r) ∨
        at32 (hc (moveRam r)) + 768 = at32 (hc r) + 16 * sv32 (speed r) ∨ at32 (hc (moveRam r)) + 1024 = at32 (hc r) + 16 * sv32 (speed r))) := k
  have a1 := at32_place r
  have a2 := at32_place (moveRam r)
  obtain ⟨_, b, c⟩ := sv_16 (speed r) ok
  have b1 : (at32 (hc r)).toNat < 65536 * 256 := by
    have h1 := (r 0x6D).toNat_lt; have h2 := (r 0x86).toNat_lt; have h3 := (r 0x400).toNat_lt
    unfold placeR at a1; omega
  have b2 : (at32 (hc (moveRam r))).toNat < 65536 * 256 := by
    have h1 := (moveRam r 0x6D).toNat_lt; have h2 := (moveRam r 0x86).toNat_lt; have h3 := (moveRam r 0x400).toNat_lt
    unfold placeR at a2; omega
  have b3 : 1024 ≤ (at32 (hc r)).toNat := by
    have : 1024 ≤ at32 (hc r) := by
      have i := i; have w := wo
      unfold at32
      generalize hc r = a at *
      obtain ⟨pg, px, sub, lp, lx, rp, rx, plat, spd, xs, p755, t785, fc⟩ := a
      simp only [HC.L, HC.P, HC.D, pos16] at *
      bv_decide
    exact UInt32.le_iff_toNat_le.1 this
  have sum : ((at32 (hc r) + 16 * sv32 (speed r)).toNat : Int) = placeR r + 16 * sv (speed r) := by
    rw [UInt32.toNat_add, UInt32.toNat_mul]
    simp only [show (16 : UInt32).toNat = 16 from rfl]
    split at c <;> omega
  rcases k with ⟨v, k⟩ | ⟨v, near, small, k⟩
  · refine ⟨readX (raw (source r)), by rw [e1, x_move, v]; rfl, ?_⟩
    rw [show placeR q = placeR r + 16 * sv (speed r) by rw [e2, ← a2, k, sum]]
    exact .free mv
  · have pl (n : UInt32) (n4 : n.toNat ≤ 1024) (k : at32 (hc (moveRam r)) + n = at32 (hc r) + 16 * sv32 (speed r)) : placeR q = placeR r + 16 * sv (speed r) - n.toNat := by
      have k := congrArg UInt32.toNat k
      rw [UInt32.toNat_add] at k
      rw [e2]; omega
    have near : (footOf r).p / 256 - 1 ≤ placeR q / 256 := by
      have near := UInt16.le_iff_toNat_le.1 near
      have small := UInt16.lt_iff_toNat_lt.1 small
      rw [UInt16.toNat_add] at near
      simp only [show (1 : UInt16).toNat = 1 from rfl, show (0xFFFF : UInt16).toNat = 65535 from rfl] at near small
      have h1 : (hc r).P.toNat = Push.px r := Steer.px_at r
      have h2 : (hc (moveRam r)).P.toNat = Push.px (moveRam r) := Steer.px_at _
      have h3 := (r 0x400).toNat_lt; have h4 := (moveRam r 0x400).toNat_lt
      show placeR r / 256 - 1 ≤ _
      rw [e2, Steer.px_place, Steer.px_place]
      omega
    have held {y : X} (e : y = readX (raw (source r)) ∨ y = stopped (readX (raw (source r))) 0) : Round.Takes (footOf r) y (placeR q) (airOf q) := by
      rcases k with k | k | k | k
      · exact .held 1 mv e (by decide) (by decide) (by have := pl 256 (by decide) k; simp only [show (256 : UInt32).toNat = 256 from rfl] at this; omega) near
      · exact .held 2 mv e (by decide) (by decide) (by have := pl 512 (by decide) k; simp only [show (512 : UInt32).toNat = 512 from rfl] at this; omega) near
      · exact .held 3 mv e (by decide) (by decide) (by have := pl 768 (by decide) k; simp only [show (768 : UInt32).toNat = 768 from rfl] at this; omega) near
      · exact .held 4 mv e (by decide) (by decide) (by have := pl 1024 (by decide) k; simp only [show (1024 : UInt32).toNat = 1024 from rfl] at this; omega) near
    rcases v with v | v
    · exact ⟨_, by rw [e1, x_move, v]; rfl, held (.inl rfl)⟩
    · exact ⟨_, by rw [e1, x_move, v]; rfl, held (.inr rfl)⟩

#print axioms Strolls.lifted_on
#print axioms takes_at
end Smb.Level.Surface.Soon

namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Soon Smb.Level.Fall
open Smb.Bound.SpeedLink (hc speedOk)
open Smb.Bound.Opening33 (X stopped readX)
open Smb.Routine.EnemyBox (at16)

variable {r s q e : Ram}

/-- **What is asked of the state**, anywhere on the screen, up to the pole. -/
structure FitE (r : Ram) : Prop extends FitW r where
  /-- From pixel 3133.5 on, from where a frame can take him to the four columns, the map is there. -/
  map : mapped ≤ placeR r → Ground r
  /-- From pixel 3090 on he is not at the screen's left edge. -/
  gap : clear ≤ placeR r → 4 ≤ Wide.dist r

theorem FitE.of_whole (W : Wide.Whole 3162 r) (airy : Falling.Airy r) (grounded : r 0xB5 = 1 → Grounded r) (page : r 0xB5 ≤ 1) (top : r 0xB5 = 0 → 9 ≤ r 0xCE)
    (map : mapped ≤ placeR r → Ground r) : FitE r :=
  { FitW.of_whole W (by decide) airy grounded page top with
    map := map
    gap := fun h => by
      have a := W.gap_left (by decide) (k := 4) (by omega)
      have b := W.dist (by decide)
      have := Wide.place_px r
      have := W.high
      rcases Int.lt_or_le (Wide.dist r) 0 with k | k
      · omega
      · have := b.2.2 k; omega }

theorem FitE.of_fit8 (f : Fit8 r) (low : 16 ≤ (hc r).L.toNat) (read : Wide.Read r) : FitE r :=
  { f.toFit7.wide low read with
    map := f.map
    gap := fun _ => by
      have px := Wide.gap_place f.inside f.world
      have g : 4 ≤ Wide.gap r := UInt16.le_iff_toNat_le.1 f.inside.1
      unfold Wide.dist; rw [← screen_left]; omega }

section
variable (f : FitE r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q)
include f m z st mv

/-- From pixel 3090 on he gains at most 640. -/
theorem FitE.gain_far (far : clear ≤ placeR r) (p : Pushes q e) : placeR e ≤ placeR r + 640 :=
  (f.toFitW.gain m z st mv p).resolve_right fun k => by have := f.gap far; have := k.1; omega

omit z in
/-- He is at most 4 pixels in the floor, and on his way down there. -/
theorem FitE.soft (e8 : r 0x0E = 8) (one : q 0xB5 = 1) : Soft4 q := by
  have h := st.same
  have k := Strolls.sinks (f.toFitW.sink m h e8 mv) (f.toFitW.strolls m h e8) (f.toFitW.air h) (f.toFitW.ground h) one
  exact ⟨cat_b5 _ _ k.1, fun y => by
    rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact k.2 (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact y)⟩

/-- **At the pole's columns the collision is the one that is known.** -/
theorem FitE.site (e8 : r 0x0E = 8) (p : AtPost q) : Site q ∧ Soft4 q := by
  have mo := f.toFitW.moved m z st mv
  have := p.1.1
  obtain ⟨x, x1, x2⟩ := near_px p.1
  exact ⟨mv.site (st.same.ground (f.map (by omega))) p.2 x x1 x2, f.soft m st mv e8 p.2⟩

omit z in
/-- **From pixel 3090 on his routine is a step `Takes`.** -/
theorem FitE.takes (e8 : r 0x0E = 8) (far : clear ≤ placeR r) (o : s 0xB5 = 1) (one : q 0xB5 = 1) :
    ∃ y : X, readX q = stopped y y.v ∧ Round.Takes (footOf r) y (placeR q) (airOf q) := by
  have h := st.same
  have d := Wide.dist_shown f.shown (UInt16.lt_trans f.world (by decide)) f.low
  have g := f.gap far
  have k : (Wide.gap r : Int) = Wide.dist r := d.2.2.1 (by omega)
  rw [← h.foot]
  refine takes_at (f.toFitW.strolls m h e8 o) (by rw [h.edge]; exact f.edge) (by rw [h.left]; exact f.world) ?_ mv.agree one
  rw [h.hc]
  exact ⟨UInt16.le_iff_toNat_le.2 (by show 4 ≤ Wide.gap r; omega), UInt16.le_iff_toNat_le.2 (by show Wide.gap r ≤ 240; omega)⟩

end

/-- **He is right of the goombas, with the box of this frame.** -/
theorem FitW.right (f : FitW r) (m : late.Mem r) (z : r 0x70B = 0) (st : Steered r s) (mv : Moved s q) (bx : Boxed q) (sc : ∀ a ∈ boxed8, e a = q a) (e8 : e 0x0E = 8) (b : By1 q e) (lo : 769792 ≤ placeR q) (hi : placeR q < 1048576) : ∃ m, Right m e := by
  have h := st.same
  have R := f.ran m z st mv
  have ed : Stride.edge (hc s) = true := by rw [h.edge]; exact f.edge
  have wo : (hc s).L < 0xFF00 := by rw [h.left]; exact f.world
  have sp : speedOk (s 0x57) = true := by rw [h _ (by decide)]; exact f.speed
  obtain ⟨lock, lr, hm⟩ := Stride.hc_move (h.dry (mem_dry m).1).spring
  have st := Stride.stride_c (hc s) (Stride.speed s) lock lr 0 (Stride.speed_ok sp) ed wo
  simp only at st
  rw [← hm] at st
  obtain ⟨_, st1, _, _⟩ := st
  have eL : (hc (moveRam s)).L = edge16 q := by unfold edge16; rw [mv.agree 0x71A (by decide), mv.agree 0x71C (by decide)]; rfl
  have eR : (hc (moveRam s)).R = at16 (q 0x71B) (q 0x71D) := by rw [mv.agree 0x71B (by decide), mv.agree 0x71D (by decide)]; rfl
  have st1 : at16 (q 0x71B) (q 0x71D) = edge16 q + 255 := by
    unfold Stride.edge at st1
    simp only [Bool.and_eq_true, beq_iff_eq] at st1
    rw [← eR, ← eL]; exact st1.1
  have ee : edge16 e = edge16 q := by unfold edge16; rw [sc 0x71A (by decide), sc 0x71C (by decide)]
  have pq : 3007 ≤ Push.px q ∧ Push.px q < 4096 := by
    have := (q 0x400).toNat_lt
    rw [px_place] at lo hi; omega
  have nq : (at16 (q 0x6D) (q 0x86)).toNat = Push.px q := px_at q
  have ne : (at16 (e 0x6D) (e 0x86)).toNat = Push.px e := px_at e
  have dq : Wide.dist q = (Push.px q : Int) - (edge16 q).toNat := rfl
  have sh := R.shown
  rw [dq] at sh
  obtain ⟨_, b⟩ := b
  refine ⟨at16 (q 0x6D) (q 0x86), e8, ⟨?_, ?_, ?_, ?_, ?_⟩, by rw [ne]; omega⟩
  · unfold Boxed HisBox at bx; unfold HisBox
    rw [ee, sc 0x4AC (by decide), sc 0x4AE (by decide)]; exact bx
  · rw [ee]
    have l : edge16 q ≤ at16 (q 0x6D) (q 0x86) := UInt16.le_iff_toNat_le.2 (by rw [nq]; omega)
    refine ⟨l, UInt16.le_iff_toNat_le.2 ?_⟩
    rw [UInt16.toNat_sub_of_le _ _ l, nq]; show _ ≤ 239; omega
  · rw [UInt16.le_iff_toNat_le, UInt16.toNat_add, ne, nq, show (1 : UInt16).toNat = 1 from rfl]; omega
  · rw [ee, sc 0x71B (by decide), sc 0x71D (by decide)]; exact st1
  · rw [UInt16.lt_iff_toNat_lt, nq, show (0x4000 : UInt16).toNat = 16384 from rfl]; omega

/-- `Rimmed` does not spoil the count of `Lifted`. -/
theorem lifted_gain (g : placeR e ≤ placeR r + 640 ∨ Rimmed r e) (j : Nat) (h : placeR r < stomped + 640 * j) : placeR e < stomped + 640 * (j + 1 : Nat) := by
  rcases g with g | g
  · omega
  · have g := g.2
    rw [px_place] at h ⊢
    have := (e 0x400).toNat_lt; omega

#print axioms FitE.of_whole
#print axioms FitE.site
#print axioms FitE.takes
#print axioms FitW.right
end Smb.Level.Surface.Steer
