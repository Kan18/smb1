import Smb.Level.Surface.PoleFooting
import Smb.Level.Surface.FairPlace

/-!
# `Fit` carried without a map

`Tread r q r'`: one run that is not paused, with what is needed of the collision and no more: his height only gets smaller (`Falling.Lower`), and down in the floor he lands.
A stomp behind the collision may change his speed. `TreadOn`: without a stomp; rising behind it, he rose the same before it. Row 11 is all that is asked of the map, and only
through `floor`. `Footed.on` and `Fit.on` are `Footed.next` and `Fit.next` from it.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy Lower)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.Opening33 (readX)

/-- `r`: his routine begins; `q`: behind it, at `$B15A`; `r'`: his routine in the next frame. -/
structure Tread (r q r' : Ram) : Prop where
  sink : Sink r q
  moves : r 0xB5 = 1 → Moves r
  air : Airy r
  low : Lower q r'
  floor : q 0xB5 = 1 → 0xB0 ≤ q 0xCE → q 0xCE < 0xB5 → q 0x9F < 0x80 → r' 0x1D = 0 ∧ r' 0xCE = 0xB0
structure TreadOn (r q r' : Ram) : Prop extends Tread r q r' where
  rises : r' 0xB5 = 1 → q 0xCE < 0xB5 → Rising r' → airOf r' = airOf q

variable {r q r' : Ram}

/-- `Step.sinks`, from what it uses. -/
theorem Tread.sinks (g : Tread r q r') (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) :
    (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) := by
  by_cases o : r 0xB5 = 1
  · obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
    exact soft_air (c := footOf r) g.air.fair g.air.row ⟨(h o).air, (h o).floor⟩ mv
  · have := g.sink.enters o one
    generalize airOf q = b at *
    refine ⟨by generalize b.p = p at *; bv_decide, fun k => ?_⟩
    generalize b.p = p at *; exfalso; bv_decide

/-- `Step.lifts`, from what it uses. -/
theorem Tread.lifts (g : Tread r q r') (h : Footed r) (one : q 0xB5 = 1) (up : 0x8000 ≤ (airOf q).w) (high : 0xA200 ≤ (airOf q).p) : airOf q ∈ lifts := by
  by_cases o : r 0xB5 = 1
  · obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
    have G := h.ground o
    have L := h.lift o
    generalize airOf q = b at *
    generalize placeR q = m at mv
    cases mv with
    | ground _ s _ => exact (u16_absurd (by rw [show (footOf r).air.w = 0 from (g.air.row s).2]; decide) up).elim
    | jump _ _ s _ p5 _ => exact leap_low_lift (g.air.row s).1 p5 (G.floor s) _ high
    | flight _ _ s _ hi slow _ way =>
      by_cases d : (footOf r).air.w < 0x8000
      · exact (u16_absurd (down_way way hi (slow d)).2 up).elim
      · have up' := u16_dn d
        have hp : 0xA200 ≤ (footOf r).air.p := by
          have := up_way way hi d
          generalize (footOf r).air.p = p at *; generalize b.p = p' at *; bv_decide
        exact lifts_next (L ⟨s, up', hp⟩) up' hi way high
  · have := g.sink.enters o one
    generalize (airOf q).p = p at *; exfalso; bv_decide

theorem cat_mono (a b m : UInt8) (h : a ≤ b) : cat a m ≤ cat b m := by unfold cat; bv_decide
theorem cat_b0 (m : UInt8) : cat 0xB0 m < 0xB100 := by unfold cat; bv_decide

/-- **One run keeps `Grounded`, with or without a stomp, at every place.** -/
theorem Tread.grounded (g : Tread r q r') (h : r 0xB5 = 1 → Grounded r) (one' : r' 0xB5 = 1) : Grounded r' := by
  have one : q 0xB5 = 1 := g.low.1.symm.trans one'
  obtain ⟨m1, m2⟩ := g.sinks h one
  have low : (airOf r').p ≤ (airOf q).p := by
    show cat (r' 0xCE) (r' 0x416) ≤ cat (q 0xCE) (q 0x416)
    rw [g.low.2.1]; exact cat_mono _ _ _ g.low.2.2
  rcases u16_split (airOf q).p 0xB000 with k | k
  · have := UInt16.lt_of_le_of_lt low k
    exact ⟨fun _ => this, fun _ => UInt16.lt_trans this (by decide)⟩
  · have y1 : 0xB0 ≤ q 0xCE := by rw [← (cat_ge (q 0xCE) (q 0x416)).2.2.2.1]; exact k
    obtain ⟨s, c⟩ := g.floor one y1 (UInt8.lt_of_le_of_lt (cat_b5 _ _ m1) (by decide)) (by rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact m2 k)
    refine ⟨fun n => absurd s n, fun _ => ?_⟩
    show cat (r' 0xCE) (r' 0x416) < 0xB100
    rw [c]; exact cat_b0 _

/-- **One run without a stomp keeps `Footed`, at every place.** -/
theorem Footed.on (h : Footed r) (g : TreadOn r q r') : Footed r' := by
  refine ⟨g.toTread.grounded h.ground, fun one' up => ?_⟩
  have one : q 0xB5 = 1 := g.low.1.symm.trans one'
  have e := g.rises one' (UInt8.lt_of_le_of_lt (cat_b5 _ _ (g.toTread.sinks h.ground one).1) (by decide)) up
  have hu := up.2
  rw [e] at hu ⊢
  exact g.toTread.lifts h (g.low.1.symm.trans one') hu.1 hu.2

/-- **He stays on the screen**: `$B5` ≤ 1 behind the frame. -/
theorem Tread.page (g : Tread r q r') : r' 0xB5 ≤ 1 := by rw [g.low.1]; exact g.sink.page'

/-- **`Fit.next` at every place.** -/
theorem Fit.on (h : Fit r) (g : TreadOn r q r') (f : r 0xB5 = 1 → q 0xB5 = 1 → 3100 * 256 ≤ placeR r → Frame r q r')
    (near : 3150 * 256 ≤ placeR r' → 3100 * 256 ≤ placeR r) (sane : 3100 * 256 ≤ placeR r → Sane (readX r)) (sane' : 3100 * 256 ≤ placeR r' → Sane (readX r'))
    (air' : Airy r') (place : placeR r < 807168) (place' : placeR r' < 807168) : Fit r' := by
  have ft := h.footed.on g
  refine ⟨ft, fun one' far => ?_⟩
  by_cases up : Rising r'
  · have one : q 0xB5 = 1 := g.low.1.symm.trans one'
    have o : r 0xB5 = 1 := by
      by_cases o : r 0xB5 = 1
      · exact o
      · have := g.sink.enters o one
        rw [← g.rises one' (UInt8.lt_of_le_of_lt (cat_b5 _ _ (g.toTread.sinks h.footed.ground one).1) (by decide)) up] at this
        have k := up.2.2
        generalize (airOf r').p = p at *; exfalso; bv_decide
    have F := f o one (near far)
    have st := place_step F.moves F.move
    have := F.push
    have := F.gain
    have start := h.from o g.air (sane (near far)) place
    exact start.next (F.goes start.inv ⟨by omega, by omega⟩)
  · exact from_ram air' (sane' (by omega)) place' (ft.ground one') fun k => absurd k up

#print axioms Tread.grounded
#print axioms Footed.on
#print axioms Fit.on
end Smb.Level.Surface.Soon
