import Smb.Level.Surface.EdgeWay
import Smb.Level.Surface.RoverStep
import Smb.Level.Surface.ShrinkAir
import Smb.Level.Play.SizeVert

/-!
# A hurt Mario near the floor: `Perch`, what is kept instead of `Rove`

`Rove` says of a Mario in the air that he is above the floor's top edge (`Grounded.air`). A hurt Mario need not be. There are two more states, both on the floor with `$1D` ≠ 0:

* `Stuck`: the hit itself sets `$1D` = 1 while he stands. He has no speed, and the first collision lands him.
* `Primed`: while the picture shrinks (`$70B` = 1) his routine may start a jump, but does not move him. He has the speed of a jump and still the height of the floor. This lasts until the picture is done, which can be
  as late as his first frame under control.

`Perch K r`: `Grounded`, `Stuck` or `Primed`, and the rest of `Rove`; `K` is what walls and the screen's edge have added to his place while a jump stood still.

* `Perch.walks`: a frame that moves him (`$70B` = 0) leaves `Grounded`: only `K` tells the end from `Rove`. It is said for any `$0E`, so it holds of the first frame of control too.
* `Perch.sizes`: a frame that does not move him keeps `Perch`.

`Touch q e` is what the collision has to be known to do. The only numbers of 1-1 are the floor's row `$B0` and pixel 3020, that of `Lifted`.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy air_goes)
open Smb.Level.Surface.Round (Sane)
open Smb.Bound.Opening33 (X readX raw source)
open Smb.Bound.SpeedPlay (mvConc)

/-- Pixel 3020 (as in `Lifted`). -/
local notation "stomped" => (773120 : Int)

variable {r q e : Ram} {K : Nat}

/-! ## The states -/

/-- A jump has started on the floor, and has not moved him yet. -/
structure Primed (r : Ram) : Prop where
  up : r 0x1D = 1
  air : ∃ xa, airOf r = leap 0xB000 xa
  /-- He is at the height where the jump started: the gravity on the way up stays that of a jump whatever the pad says. -/
  origin : r 0x708 = r 0xCE
  gap : r 0x706 = 1

/-- He stands on the floor, but `$1D` says that he is in the air. -/
structure Stuck (r : Ram) : Prop where
  up : r 0x1D ≠ 0
  low : 0xB000 ≤ (airOf r).p
  high : (airOf r).p < 0xB100
  still : (airOf r).w = 0

/-- `Lifted` with `K` more. -/
def LiftedBy (K : Nat) (r : Ram) : Prop := r 0xB5 = 1 → Rising r → airOf r ∈ lifts ∨ ∃ j : Nat, placeR r < stomped + K + 640 * j ∧ Soar j (airOf r)

structure Perch (K : Nat) (r : Ram) : Prop where
  foot : r 0xB5 = 1 → Grounded r ∨ Stuck r ∨ Primed r
  page : r 0xB5 ≤ 1
  lifted : Primed r ∨ LiftedBy K r
  sane : Sane (readX r)

theorem Lifted.by0 (h : Lifted r) : LiftedBy 0 r := fun one up => (h one up).imp id fun ⟨j, p, k⟩ => ⟨j, by omega, k⟩
/-- `K` does not matter while he is left of pixel 3020. -/
theorem LiftedBy.lifted (h : LiftedBy K r) (s : K = 0 ∨ placeR r < stomped) : Lifted r := fun one up => (h one up).imp id fun ⟨j, p, k⟩ => ⟨j, by omega, k⟩
theorem LiftedBy.more {L : Nat} (h : LiftedBy K r) (l : K ≤ L) : LiftedBy L r := fun one up => (h one up).imp id fun ⟨j, p, k⟩ => ⟨j, by omega, k⟩
theorem Perch.more {L : Nat} (h : Perch K r) (l : K ≤ L) : Perch L r := ⟨h.foot, h.page, h.lifted.imp id (·.more l), h.sane⟩

/-- **`Rove` is `Perch`.** -/
theorem _root_.Smb.Level.Surface.Steer.Rove.perch (h : Steer.Rove r) : Perch 0 r := ⟨fun one => .inl (h.grounded one), h.page, .inr h.lifted.by0, h.sane⟩

theorem Primed.word (h : Primed r) : (airOf r).p = 0xB000 := by obtain ⟨xa, e⟩ := h.air; rw [e]; rfl
theorem Primed.rises (h : Primed r) : ¬ (airOf r).w < 0x8000 := by obtain ⟨xa, e⟩ := h.air; rw [e]; exact leap_up_w _ _

/-- **And `Perch` is `Rove`** short of pixel 3150, if he is not one of the two. -/
theorem Perch.rove (h : Perch K r) (g : r 0xB5 = 1 → Grounded r) (s : K = 0 ∨ placeR r < stomped) (far : placeR r < 806400) : Steer.Rove r := by
  refine ⟨g, h.page, ?_, h.sane, fun _ p => absurd p (by omega)⟩
  rcases h.lifted with P | L
  · intro one _
    have := (g one).air (by rw [P.up]; decide)
    rw [P.word] at this; exact absurd this (by decide)
  · exact L.lifted s

/-- He is not `Stuck`. From the first frame on in which his routine has run. -/
def Unstuck (r : Ram) : Prop := r 0xB5 = 1 → Grounded r ∨ Primed r

/-! ## His routine -/

/-- **A jump that waited goes on like any other**: the next movement is that of a jump's first frame. -/
theorem primed_goes (d : Fall.Dry r) (n : r 0x0E ≠ 0x0B) (P : Primed r) : airOf (moveRam r) = airMove (airOf r) false := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x704, 0x0E, 0x708, 0x706] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x0E, 0x708, 0x706] : List UInt16)) : s i = source r i :=
    (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have ns : (jumpInOf q).starts = false := by
    unfold JumpIn.starts jumpInOf
    simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim, P.up]; simp
  have e : source r = q := by show jumpApply q = q; unfold jumpApply; rw [ns]; rfl
  have k (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x0E, 0x708, 0x706] : List UInt16)) : s i = r i :=
    (hs i h).trans (by rw [e]; exact hq i (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by rw [k _ (by decide)]; exact n
  have raw1 : raw (source r) = jumpSwimApply s := by
    show mvConc (xPhysApply (source r)) = _
    unfold mvConc
    rw [phys_frame _ _ (by decide), show source r 0x1D = 1 from (hs _ (by decide)).symm.trans ((k _ (by decide)).trans P.up)]; rfl
  have nf : Smb.Model.Play.airFall s = false := by
    have h9 : ¬ r 0x9F < 0x80 := up_9F P.rises
    unfold Smb.Model.Play.airFall
    rw [k 0x9F (by decide), k 0x708 (by decide), k 0xCE (by decide), k 0x706 (by decide), P.origin, P.gap, decide_eq_false h9]
    simp
  have m := (Falling.swim_to hE).1
  rw [nf, ← raw1, show airOf s = airOf r from airOf_congr fun i hi => k i (by revert i; decide)] at m
  exact (airOf_congr fun i hi => move_up r i (by revert i; decide)).trans m

/-- **`air_sizes`, with the cells of the jump's start.** -/
theorem size_goes (d : Fall.Dry r) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) :
    (sizeRam r 0x1D = r 0x1D ∧ airOf (sizeRam r) = airOf r ∧ sizeRam r 0x708 = r 0x708 ∧ sizeRam r 0x706 = r 0x706) ∨
    (r 0x1D = 0 ∧ sizeRam r 0x1D = 1 ∧ airOf (sizeRam r) = leap (airOf r).p (r 0x700) ∧ sizeRam r 0x708 = sizeRam r 0xCE ∧ sizeRam r 0x706 = 1) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0x1D, 0x708, 0x706] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  have M (i : UInt16) (h : i ∈ ([0xCE, 0x1D, 0x708, 0x706] : List UInt16)) : sizeRam r i = source r i := by
    refine Eq.trans ?_ (phys_frame (source r) i (by revert i; decide))
    show relApply (scrollApply (ctrl2Apply (xPhysApply (source r)))) i = _
    unfold scrollApply
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      · simp (config := { decide := true }) (disch := decide) only [relApply, Smb.Routine.scrollRam_frame]
        rfl
  have a := Falling.air_sizes d st
  cases hj : (jumpInOf q).starts
  · have e : source r = q := by show jumpApply q = q; unfold jumpApply; rw [hj]; rfl
    have s1 : sizeRam r 0x1D = r 0x1D := by rw [M _ (by decide), e, hq _ (by decide)]
    rcases a with ⟨_, a⟩ | ⟨a, b, _⟩
    · exact .inl ⟨s1, a, by rw [M _ (by decide), e, hq _ (by decide)], by rw [M _ (by decide), e, hq _ (by decide)]⟩
    · rw [s1, a] at b; exact absurd b (by decide)
  · have src := jump_set q hj
    change source r = _ at src
    have s1 : sizeRam r 0x1D = 1 := by rw [M _ (by decide), src]; rfl
    have z : r 0x1D = 0 := by
      have ns := hj
      unfold JumpIn.starts jumpInOf at ns
      have w : q 0x704 = 0 := by have := d.swim; simpa (config := { decide := true }) [q, crouchApply, ctrlInApply] using this
      simp only [hq 0x1D (by decide), w] at ns
      rcases st with h | h | h
      · exact h
      · rw [h] at ns; simp at ns
      · rw [h] at ns; simp at ns
    rcases a with ⟨b, _⟩ | ⟨_, _, a⟩
    · rw [s1, z] at b; exact absurd b (by decide)
    · exact .inr ⟨z, s1, a, by rw [M _ (by decide), M _ (by decide), src]; rfl, by rw [M _ (by decide), src]; rfl⟩

/-! ## The collision -/

/-- **What has to be known of the collision**: `q` in front of it, `e` behind it. -/
structure Touch (q e : Ram) : Prop where
  air : Shrink.Air q e
  kept : ∀ i ∈ ([0xB5, 0x416, 0x709, 0x70A, 0x706, 0x708] : List UInt16), e i = q i
  /-- In the floor by 4 pixels at most, and not on his way up: he lands. -/
  floor : q 0xB5 = 1 → 0xB0 ≤ q 0xCE → q 0xCE < 0xB5 → q 0x9F < 0x80 → e 0x1D = 0 ∧ e 0xCE = 0xB0
  /-- Near the floor no brick gives him a speed. -/
  rise : q 0xB5 = 1 → 0xA2 ≤ q 0xCE → q 0xCE < 0xB0 → 0x80 ≤ q 0x9F → q 0x9F ≠ 0xFE → e 0x9F ≠ 0xFE
  /-- A jump that has not moved him stays, or he hits something with his head and lands. -/
  prime : q 0xB5 = 1 → q 0x1D = 1 → q 0xCE = 0xB0 → q 0x9F = 0xFB ∨ q 0x9F = 0xFC → (e 0x1D = 1 ∧ e 0x9F = q 0x9F) ∨ (e 0x1D = 0 ∧ e 0xCE = 0xB0 ∧ e 0x9F = 0)

private theorem down_row (a : UInt8) : a &&& 0xF0 ≤ a := by bv_decide
private theorem fe_word (b : UInt8) : 0xFE00 ≤ cat 0xFE b := by unfold cat; bv_decide

theorem Touch.drop (h : Touch q e) : e 0xCE ≤ q 0xCE := by
  rcases h.air with u | l
  · rw [u.y]; exact UInt8.le_refl _
  · rw [l.y]; exact down_row _
theorem Touch.word (h : Touch q e) : (airOf e).p ≤ (airOf q).p := by
  show cat (e 0xCE) (e 0x416) ≤ cat (q 0xCE) (q 0x416)
  rw [h.kept 0x416 (by decide)]; exact cat_mono _ _ _ h.drop

/-- **Who rises behind the collision near the floor did so before it.** -/
theorem Touch.rose (h : Touch q e) (one : q 0xB5 = 1) (up : Rising e) (free : 0xB0 ≤ q 0xCE → q 0x9F < 0x80) : airOf e = airOf q := by
  have v : ¬ e 0x9F < 0x80 := Falling.not_down up
  have y := Falling.high_byte up
  rcases h.air with u | l
  · have same (k : e 0x9F = q 0x9F) : airOf e = airOf q := airOf_congr fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · exact u.y
      · exact h.kept _ (by decide)
      · exact k
      · exact u.f
      · exact h.kept _ (by decide)
      · exact h.kept _ (by decide)
    rcases u.v with k | ⟨hi, k | k | k⟩
    · exact same k
    · rw [k] at v; exact absurd (by decide) v
    · rw [k] at v; exact absurd (by decide) v
    · by_cases f : q 0x9F = 0xFE
      · exact same (k.trans f.symm)
      · have lo : q 0xCE < 0xB0 := UInt8.not_le.1 fun b => UInt8.not_lt.2 hi (free b)
        exact absurd k (h.rise one (by rw [← u.y]; exact y) lo hi f)
  · rw [l.v] at v; exact absurd (by decide) v

/-- He has landed on the floor, or was above it. -/
theorem Touch.grounded (h : Touch q e) (one : q 0xB5 = 1) (low : (airOf q).p < 0xB500) (slow : 0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) : Grounded e := by
  rcases u16_split (airOf q).p 0xB000 with k | k
  · have := UInt16.lt_of_le_of_lt h.word k
    exact ⟨fun _ => this, fun _ => UInt16.lt_trans this (by decide)⟩
  · have y1 : 0xB0 ≤ q 0xCE := by rw [← (cat_ge (q 0xCE) (q 0x416)).2.2.2.1]; exact k
    obtain ⟨s, c⟩ := h.floor one y1 (UInt8.lt_of_le_of_lt (cat_b5 _ _ low) (by decide)) (by rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact slow k)
    refine ⟨fun n => absurd s n, fun _ => ?_⟩
    show cat (e 0xCE) (e 0x416) < 0xB100
    rw [c]; exact cat_b0 _

private theorem row_b0 {y m : UInt8} (h : 0xB000 ≤ cat y m) : 0xB0 ≤ y := by unfold cat at h; bv_decide
private theorem nine_low {v f : UInt8} (h : cat v f < 0x8000) : v < 0x80 := by unfold cat at h; bv_decide

/-- The two ends put together. -/
theorem Touch.ends (h : Touch q e) (low : q 0xB5 = 1 → (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000))
    (rose : q 0xB5 = 1 → 0x8000 ≤ (airOf q).w → 0xA200 ≤ (airOf q).p → airOf q ∈ lifts ∨ ∃ j : Nat, placeR e < stomped + K + 640 * j ∧ Soar j (airOf q)) :
    (e 0xB5 = 1 → Grounded e) ∧ LiftedBy K e := by
  have b : e 0xB5 = q 0xB5 := h.kept _ (by decide)
  refine ⟨fun one => h.grounded (b.symm.trans one) (low (b.symm.trans one)).1 (low (b.symm.trans one)).2, fun one up => ?_⟩
  have one := b.symm.trans one
  have a := h.rose one up fun y => nine_low ((low one).2 (by show 0xB000 ≤ cat _ _; rw [(cat_ge (q 0xCE) (q 0x416)).2.2.2.1]; exact y))
  have k := up.2
  rw [a] at k ⊢
  exact rose one k.1 k.2

/-! ## A frame that moves him -/

theorem still_way {a b : AirS} (h : b ∈ airWays a) (w : a.w = 0) : b.p = a.p ∧ b.w < 0x8000 := by
  unfold airWays at h
  rw [w, ite_eq_left (by decide : (0 : UInt16) < 0x8000)] at h
  obtain rfl := List.mem_singleton.1 h
  refine ⟨by simp only [airMove, w]; bv_decide, ?_⟩
  simp only [airMove, w, Smb.Routine.gravityVel, ite_true]; bv_decide

/-- `Tread.sinks`, wherever he is on the screen. -/
theorem sinks_on (sink : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) :
    (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) := by
  have M := sink.mid
  generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
  have g : Rides (Soon.mid r) x x := {
    sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := ⟨rfl, rfl, UInt8.le_refl _⟩
    rises := .inl fun _ _ _ => rfl }
  obtain ⟨_, t⟩ := g.tread
  have k := t.sinks (mid_grounded h) ((M.vert _ (by decide)).trans one)
  rwa [show airOf x = airOf q from airOf_congr fun i hi => M.vert i (by revert i; decide)] at k

/-- **Behind a movement he is above the floor or in it by 4 pixels at most, on his way down**, and rises near it only as from a jump off it or a stomp. -/
theorem Perch.moved (P : Perch K r) (S : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (one : q 0xB5 = 1) :
    ((airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000)) ∧
      (0x8000 ≤ (airOf q).w → 0xA200 ≤ (airOf q).p → airOf q ∈ lifts ∨ ∃ j : Nat, placeR r < stomped + K + 640 * j ∧ Soar (j + 1) (airOf q)) := by
  have n : r 0x0E ≠ 0x0B := by rw [S.engine]; decide
  have aq : airOf q = airOf (moveRam r) := airOf_congr fun i hi => S.move i (by revert i; decide)
  have walk (g : r 0xB5 = 1 → Grounded r)  := sinks_on S moves air g one
  by_cases o : r 0xB5 = 1
  · rcases P.foot o with g | s | p
    · refine ⟨walk fun _ => g, fun w hi => ?_⟩
      have M := S.mid
      generalize (fun i => if i ∈ Soon.vert then q i else moveRam (Soon.mid r) i) = x at M
      have ax : airOf x = airOf q := airOf_congr fun i hi => M.vert i (by revert i; decide)
      have o1 : x 0xB5 = 1 := (M.vert _ (by decide)).trans one
      have t : Rides (Soon.mid r) x x := {
        sink := M.sink, moves := fun one => (moves ((mid_off r _ (by decide)).symm.trans one)).mid, air := mid_airy air, low := ⟨rfl, rfl, UInt8.le_refl _⟩
        rises := .inl fun _ _ _ => rfl }
      rw [← ax] at w hi ⊢
      rcases t.comes (mid_grounded fun _ => g) o1 w hi with k | ⟨up0, high, way⟩
      · exact .inl k
      · have up1 : Rising r := by unfold Rising at up0 ⊢; rwa [mid_air, mid_off r _ (by decide)] at up0
        rw [mid_air] at high way
        have L : LiftedBy K r := P.lifted.resolve_left fun p => by
          have := g.air (by rw [p.up]; decide)
          rw [p.word] at this; exact absurd this (by decide)
        rcases L o up1 with k | ⟨j, l, k⟩
        · exact .inl (lifts_next k up1.2.1 high way hi)
        · exact .inr ⟨j, l, k.next up1.2.2 up1.2.1 high way w⟩
    · rcases air_goes S.dry n S.state with ⟨z, _⟩ | ⟨z, _⟩ | ⟨_, _, a⟩
      · exact absurd z s.up
      · exact absurd z s.up
      · obtain ⟨a, b⟩ := still_way a s.still
        rw [← aq] at a b
        rw [a]
        exact ⟨⟨UInt16.lt_trans s.high (by decide), fun _ => b⟩, fun w => (u16_absurd b w).elim⟩
    · obtain ⟨xa, e⟩ := p.air
      have a := primed_goes S.dry n p
      rw [← aq, e] at a
      have hi : 0xA200 ≤ (airMove (leap 0xB000 xa) false).p := by simp only [airMove, leap, cat, tbl7, jumpClass]; bv_decide
      have lo : (airMove (leap 0xB000 xa) false).p < 0xB000 := by simp only [airMove, leap, cat, tbl7, jumpClass]; bv_decide
      rw [a]
      exact ⟨⟨UInt16.lt_trans lo (by decide), fun k => (u16_absurd lo k).elim⟩, fun _ _ => .inl (leap_low_lift (by decide) (by decide) (by decide) xa hi)⟩
  · refine ⟨walk fun k => absurd k o, fun _ hi => ?_⟩
    have := S.enters o one
    exact absurd hi (UInt16.not_le.2 (UInt16.lt_trans this (by decide)))

/-- The first half of `Perch.moved`, for whoever may not know where the jump started. -/
theorem moved_low (foot : r 0xB5 = 1 → Grounded r ∨ Stuck r ∨ r 0x1D = 1 ∧ ∃ xa, airOf r = leap 0xB000 xa) (S : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (one : q 0xB5 = 1) :
    (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000) := by
  by_cases o : r 0xB5 = 1
  rotate_left
  · exact sinks_on S moves air (fun k => absurd k o) one
  have aq : airOf q = airOf (moveRam r) := airOf_congr fun i hi => S.move i (by revert i; decide)
  have way (up : r 0x1D ≠ 0) : airOf q ∈ airWays (airOf r) := by
    rcases air_goes S.dry (by rw [S.engine]; decide) S.state with ⟨z, _⟩ | ⟨z, _⟩ | ⟨_, _, a⟩
    · exact absurd z up
    · exact absurd z up
    · rw [aq]; exact a
  rcases foot o with g | s | ⟨up, xa, e⟩
  · exact sinks_on S moves air (fun _ => g) one
  · obtain ⟨a, b⟩ := still_way (way s.up) s.still
    exact ⟨by rw [a]; exact UInt16.lt_trans s.high (by decide), fun _ => b⟩
  · have a := way (by rw [up]; decide)
    rw [e] at a
    unfold airWays at a
    obtain ⟨b, _, a⟩ := List.mem_map.1 a
    have p : (airOf q).p = (leap 0xB000 xa).p + (leap 0xB000 xa).w := (congrArg AirS.p a).symm
    have lo : (airOf q).p < 0xB000 := by rw [p]; simp only [leap, cat, tbl7, jumpClass]; bv_decide
    exact ⟨UInt16.lt_trans lo (by decide), fun k => (u16_absurd lo k).elim⟩

/-- **A frame that moves him** (`$70B` = 0): he is not in the floor behind it, and rises near it only as `LiftedBy` says. `gain`: 640 at most, and `d`. -/
theorem Perch.walks (P : Perch K r) (S : Sink r q) (moves : r 0xB5 = 1 → Strolls r) (air : Airy r) (T : Touch q e)
    {d : Nat} (gain : ∀ j : Nat, placeR r < stomped + K + 640 * j → placeR e < stomped + K + d + 640 * (j + 1 : Nat)) : (e 0xB5 = 1 → Grounded e) ∧ e 0xB5 ≤ 1 ∧ LiftedBy (K + d) e := by
  have k := T.ends (K := K + d) (fun one => (P.moved S moves air one).1) fun one w hi => ((P.moved S moves air one).2 w hi).imp id fun ⟨j, p, s⟩ => ⟨j + 1, by have := gain j p; omega, s⟩
  exact ⟨k.1, by rw [T.kept _ (by decide)]; exact S.page', k.2⟩

/-! ## A frame that does not move him -/

/-- His routine while the picture shrinks, as cells. -/
structure Sizes (r q : Ram) : Prop where
  page : q 0xB5 = r 0xB5
  how : (q 0x1D = r 0x1D ∧ airOf q = airOf r ∧ q 0x708 = r 0x708 ∧ q 0x706 = r 0x706) ∨
    (r 0x1D = 0 ∧ q 0x1D = 1 ∧ airOf q = leap (airOf r).p (r 0x700) ∧ q 0x708 = q 0xCE ∧ q 0x706 = 1)

theorem Sizes.of (d : Fall.Dry r) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (a : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D, 0x706, 0x708] : List UInt16), q i = sizeRam r i) : Sizes r q := by
  refine ⟨(a _ (by decide)).trans (size_vert r _ (by decide)), ?_⟩
  rw [a 0x1D (by decide), a 0x708 (by decide), a 0x706 (by decide), a 0xCE (by decide), show airOf q = airOf (sizeRam r) from airOf_congr fun i hi => a i (by revert i; decide)]
  exact size_goes d st

private theorem leap_rows {p : UInt16} (row : p &&& 0xF00 = 0) (xa : UInt8) : (leap p xa).p = p &&& 0xFF00 ∧ (p < 0xB100 → 0xA200 ≤ p &&& 0xFF00 → leap p xa = leap 0xB000 xa) ∧ (p < 0xB000 → p &&& 0xFF00 < 0xA200) := by
  have e : p < 0xB100 → 0xA200 ≤ p &&& 0xFF00 → p &&& 0xFF00 = 0xB000 := by intro a b; bv_decide
  refine ⟨rfl, fun a b => ?_, fun a => by bv_decide⟩
  unfold leap; rw [e a b]; rfl

private theorem primed_cells {xa : UInt8} (e : airOf q = leap 0xB000 xa) : q 0xCE = 0xB0 ∧ (q 0x9F = 0xFB ∨ q 0x9F = 0xFC) := by
  have p : cat (q 0xCE) (q 0x416) = (leap 0xB000 xa).p := congrArg AirS.p e
  have w : cat (q 0x9F) (q 0x433) = (leap 0xB000 xa).w := congrArg AirS.w e
  simp only [leap, cat, tbl7, jumpClass] at p w
  generalize q 0xCE = a at *; generalize q 0x416 = b at *; generalize q 0x9F = c at *; generalize q 0x433 = d at *
  constructor <;> bv_decide

/-- A jump that waits, over the collision. -/
theorem Primed.touch (P : Primed q) (T : Touch q e) (one : q 0xB5 = 1) : Primed e ∨ (e 0x1D = 0 ∧ e 0xCE = 0xB0 ∧ e 0x9F = 0) := by
  obtain ⟨xa, a⟩ := P.air
  obtain ⟨y, v⟩ := primed_cells a
  rcases T.prime one P.up y v with ⟨s, w⟩ | l
  · refine .inl ⟨s, ⟨xa, ?_⟩, ?_, (T.kept _ (by decide)).trans P.gap⟩
    all_goals
      have u : Shrink.Up q e := T.air.resolve_right fun l => by rw [l.st] at s; exact absurd s (by decide)
    · rw [← a]; exact airOf_congr fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact u.y
        · exact T.kept _ (by decide)
        · exact w
        · exact u.f
        · exact T.kept _ (by decide)
        · exact T.kept _ (by decide)
    · rw [T.kept 0x708 (by decide), u.y]; exact P.origin
  · exact .inr l

theorem landed_grounded (h : e 0x1D = 0 ∧ e 0xCE = 0xB0) : Grounded e := ⟨fun n => absurd h.1 n, fun _ => by show cat (e 0xCE) (e 0x416) < 0xB100; rw [h.2]; exact cat_b0 _⟩

/-- **A frame that does not move him** (`$70B` = 1) keeps `Perch`, and he is not `Stuck` behind it; `d` is what a wall or the screen's edge adds to his place. -/
theorem Perch.sizes {d : Nat} (P : Perch K r) (S : Sizes r q) (air : Airy r) (T : Touch q e) (gain : placeR e ≤ placeR r + d) (sane : Sane (readX e)) : Perch (K + d) e ∧ Unstuck e := by
  have b : e 0xB5 = r 0xB5 := (T.kept _ (by decide)).trans S.page
  have on (o : r 0xB5 = 1) : q 0xB5 = 1 := S.page.trans o
  have page : e 0xB5 ≤ 1 := by rw [b]; exact P.page
  -- above the screen nothing is asked
  by_cases o : r 0xB5 = 1
  rotate_left
  · exact ⟨⟨fun one => absurd (b.symm.trans one) o, page, .inr fun one => absurd (b.symm.trans one) o, sane⟩, fun one => absurd (b.symm.trans one) o⟩
  have wait (p : Primed q) : Perch (K + d) e ∧ Unstuck e := by
    rcases p.touch T (on o) with p | l
    · exact ⟨⟨fun _ => .inr (.inr p), page, .inl p, sane⟩, fun _ => .inr p⟩
    · exact ⟨⟨fun _ => .inl (landed_grounded ⟨l.1, l.2.1⟩), page, .inr fun _ up => absurd l.1 up.1, sane⟩, fun _ => .inl (landed_grounded ⟨l.1, l.2.1⟩)⟩
  have free (low : q 0xB5 = 1 → (airOf q).p < 0xB500 ∧ (0xB000 ≤ (airOf q).p → (airOf q).w < 0x8000))
      (rose : q 0xB5 = 1 → 0x8000 ≤ (airOf q).w → 0xA200 ≤ (airOf q).p → airOf q ∈ lifts ∨ ∃ j : Nat, placeR e < stomped + (K + d : Nat) + 640 * j ∧ Soar j (airOf q)) : Perch (K + d) e ∧ Unstuck e := by
    have k := T.ends low rose
    exact ⟨⟨fun one => .inl (k.1 one), page, .inr k.2, sane⟩, fun one => .inl (k.1 one)⟩
  rcases S.how with ⟨s, a, o8, o6⟩ | ⟨z, s, a, o8, o6⟩
  · rcases P.foot o with g | g | g
    · have flat (h : 0xB000 ≤ (airOf r).p) : r 0x1D = 0 := Classical.byContradiction fun n => (u16_absurd (g.air n) h).elim
      refine free (fun _ => ?_) fun _ w hi => ?_
      · rw [a]
        by_cases h : 0xB000 ≤ (airOf r).p
        · exact ⟨UInt16.lt_trans (g.floor (flat h)) (by decide), fun _ => by rw [(air.row (flat h)).2]; decide⟩
        · exact ⟨UInt16.lt_trans (UInt16.not_le.1 h) (by decide), fun k => absurd k h⟩
      · rw [a] at w hi ⊢
        have up : r 0x1D ≠ 0 := fun z => by rw [(air.row z).2] at w; exact absurd w (by decide)
        have L : LiftedBy K r := P.lifted.resolve_left fun p => by
          have := g.air up
          rw [p.word] at this; exact absurd this (by decide)
        exact (L o ⟨up, w, hi⟩).imp id fun ⟨j, p, k⟩ => ⟨j, by omega, k⟩
    · refine free (fun _ => ?_) fun _ w _ => ?_
      · rw [a]; exact ⟨UInt16.lt_trans g.high (by decide), fun _ => by rw [g.still]; decide⟩
      · rw [a, g.still] at w; exact absurd w (by decide)
    · have c (i : UInt16) (hi : i ∈ ([0xCE, 0x708, 0x706] : List UInt16)) : q i = r i := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl
        · have := g.air; obtain ⟨xa, x⟩ := this
          rw [(primed_cells (a.trans x)).1, (primed_cells x).1]
        · exact o8
        · exact o6
      exact wait ⟨s.trans g.up, by rw [a]; exact g.air, by rw [c _ (by decide), c _ (by decide)]; exact g.origin, (c _ (by decide)).trans g.gap⟩
  · obtain ⟨row, _⟩ := air.row z
    have g : Grounded r := (P.foot o).elim id fun k => k.elim (fun k => absurd z k.up) fun k => by have := k.up; rw [z] at this; exact absurd this (by decide)
    obtain ⟨l1, l2, l3⟩ := leap_rows row (r 0x700)
    by_cases h : (airOf r).p < 0xB000
    · have k := l3 h
      refine free (fun _ => ?_) fun _ _ hi => ?_
      · rw [a, l1]; exact ⟨UInt16.lt_trans k (by decide), fun x => (u16_absurd (UInt16.lt_trans k (by decide)) x).elim⟩
      · rw [a, l1] at hi; exact (u16_absurd k hi).elim
    · have k : 0xA200 ≤ (airOf r).p &&& 0xFF00 := by have h := UInt16.not_lt.1 h; generalize (airOf r).p = p at *; bv_decide
      exact wait ⟨s, ⟨_, a.trans (l2 (g.floor z) k)⟩, o8, o6⟩

#print axioms Perch.walks
#print axioms Perch.sizes
end Smb.Level.Surface.Soon
