import Smb.Level.Play.LaunchUp
import Smb.Exec.PoleBaseOk

/-!
# No low grab off the floor

At the foot of the flagpole, as Mario's own cells see it. `Foot` is a state between two frames with `$0E` = 8. `Nears` is a frame: his routine
(`Moved`: speeds by `stepX`, as in `Paced`; heights by `airMove`, as in `LaunchUp`) and the collision with the level behind it (`Lands`).

`no_low_grab`: on no path of `Nears` from beside the pole's base block does his routine leave him rising at a height of `$A5` to `$A7` at pixel 3158 or 3159.
With `low_grab` this leaves only pixels 3176 and 3177, on the pole's right side.

What a real frame has to show for `Nears`, apart from the cells of his routine:
* `Moved`: his place changes by his speed only, so the screen's edge does not push him (`ChkPOffscr`); no springboard, no water.
* `beside`: he does not get from above `$A5` to `$A5` or more over the base block, on whose top he would land.
* `soft`: he comes to the floor at most 4 pixels deep.
* `Lands`: the collision near the block is `base`; nothing else changes his height or his way up. In particular no stomp.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- His speed cells, his place in 1/256 pixel, `$1D`, and his height and vertical speed. -/
structure Foot where
  x : X
  p : Int
  st : UInt8
  air : AirS

/-- The start of a jump from height `h` with `$700` = `xa`: `jump_set`. -/
def leap (h : UInt16) (xa : UInt8) : AirS :=
  ⟨h &&& 0xFF00, cat (tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 xa)) (tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 xa)),
    tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 xa), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 xa)⟩

/-- **His routine**: speeds, place, height. -/
inductive Moved (c : Foot) : X → Int → AirS → Prop
  | ground {y : X} {sb timer coll area : UInt8} : c.st = 0 → y = stepX c.x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb coll →
      Moved c y (c.p + 16 * sv y.v) c.air
  | jump {y : X} {st lr ab timer sb coll area : UInt8} : c.st = 0 → st ≠ 0 → 0x500 ≤ c.air.p → y = stepX c.x st lr area ab timer 8 sb coll →
      Moved c y (c.p + 16 * sv y.v) (airMove (leap c.air.p c.x.xa) false)
  | flight {y : X} {b : AirS} {st lr ab timer sb coll area : UInt8} : c.st ≠ 0 → st ≠ 0 → airHigh c.air = true → (c.air.w < 0x8000 → c.air.w < 0x7000) →
      y = stepX c.x st lr area ab timer 8 sb coll → b ∈ airWays c.air → Moved c y (c.p + 16 * sv y.v) b

/-- `$45` = 1 at the collision. -/
def rightOf (y : X) : Bool := dir y.v (y.md == 1)

/-- **The collision** at a height of `$A5` or more; higher up, only that he stays there. Away from the block (`base` is for pixels 3136 to 3199) he may be
pushed by a pixel. -/
structure Lands (y : X) (m : Int) (b : AirS) (c : Foot) : Prop where
  speeds : c.x = stopped y c.x.v
  high : b.p < 0xA500 → c.air.p < 0xA500 ∧ (c.x.v = y.v ∨ c.x.v = 0)
  near : 0xA500 ≤ b.p → 3136 ≤ m / 256 → m / 256 < 3200 →
    let o := base (m / 256) (decide (0xA800 ≤ b.p)) (decide (b.p < 0xB000)) (decide (0x8000 ≤ b.w)) y.v (rightOf y)
    c.p = m + 256 * o.1 ∧ (c.x.v = (if o.2 then 0 else y.v) ∨ c.x.v = 0)
  far : 0xA500 ≤ b.p → c.p ≤ m + 256 ∧ m ≤ c.p + 256 ∧ (c.x.v = y.v ∨ c.x.v = 0)
  floor : 0xB000 ≤ b.p → c.st = 0 ∧ 0xB000 ≤ c.air.p ∧ c.air.p < 0xB100 ∧ c.air.w < 0x8000
  sinks : 0xA500 ≤ b.p → b.p < 0xB000 → b.w < 0x8000 → c.st ≠ 0 ∧ c.air = b
  rises : 0xA500 ≤ b.p → b.p < 0xB000 → 0x8000 ≤ b.w → c.st ≠ 0 ∧ (c.air = b ∨ c.air.p = b.p ∧ c.air.w < 0x8000)
  head : 0xA500 ≤ b.p → b.p < 0xB000 → 0x8000 ≤ b.w → 3136 ≤ m / 256 → m / 256 < 3200 →
    if risesOn (m / 256) true then c.air = b else c.air.p = b.p ∧ c.air.w < 0x8000

/-- **One frame.** -/
inductive Nears (c c' : Foot) : Prop
  | idle : c'.p = c.p → c'.st = c.st → c'.air = c.air → (c'.x = { c.x with v := c'.x.v } ∨ c'.x = stopped c.x c'.x.v) → (c'.x.v = c.x.v ∨ c'.x.v = 0) → Nears c c'
  | step {y : X} {m : Int} {b : AirS} : Moved c y m b → (beside : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) → (soft : b.p < 0xB500) →
      Lands y m b c' → Nears c c'

/-! ## The heights of a jump off the floor -/

def f1 : AirS := airMove ⟨0xB000, 0xFB00, 0x28, 0x90⟩ false
def s1 : List AirS := [airMove ⟨0xB000, 0xFC00, 0x20, 0x70⟩ false, airMove ⟨0xB000, 0xFC00, 0x1E, 0x60⟩ false]

theorem heights : (0xA800 ≤ f1.p ∧ f1.p < 0xB000 ∧ 0x8000 ≤ f1.w) ∧ (∀ b ∈ airWays f1, 0xA500 ≤ b.p ∧ b.p < 0xA800 ∧ 0x8000 ≤ b.w ∧ ∀ d ∈ airWays b, d.p < 0xA500) ∧
    (∀ a ∈ s1, (0xA800 ≤ a.p ∧ a.p < 0xB000 ∧ 0x8000 ≤ a.w) ∧ ∀ b ∈ airWays a, 0xA800 ≤ b.p ∧ b.p < 0xB000 ∧ 0x8000 ≤ b.w ∧ ∀ d ∈ airWays b, d.p < 0xA500) := by
  native_decide

theorem leap_nat : ∀ n : Nat, n < 256 → (if 25 ≤ n.toUInt8 then airMove (leap 0xB000 n.toUInt8) false = f1 else airMove (leap 0xB000 n.toUInt8) false ∈ s1) ∧
    ((leap 0xB000 n.toUInt8).w = 0xFC00 ∨ (leap 0xB000 n.toUInt8).w = 0xFB00) := by native_decide

theorem page_floor (h : UInt16) (a : 0xB000 ≤ h) (b : h < 0xB100) : h &&& 0xFF00 = 0xB000 := by bv_decide
theorem leap_high (h w : UInt16) (a : 0x500 ≤ h) (b : h < 0xA500) (c : w = 0xFC00 ∨ w = 0xFB00) : (h &&& 0xFF00) + w < 0xA500 := by bv_decide

theorem leap_floor {h : UInt16} (a : 0xB000 ≤ h) (b : h < 0xB100) (xa : UInt8) :
    if 25 ≤ xa then airMove (leap h xa) false = f1 else airMove (leap h xa) false ∈ s1 := by
  have := (leap_nat xa.toNat xa.toNat_lt).1
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
  unfold leap at this ⊢
  rw [page_floor h a b]; exact this

theorem leap_up {h : UInt16} (a : 0x500 ≤ h) (b : h < 0xA500) (xa : UInt8) : (airMove (leap h xa) false).p < 0xA500 := by
  have := (leap_nat xa.toNat xa.toNat_lt).2
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
  exact leap_high h _ a b this

theorem vel_down (w : UInt16) (g : UInt8) (h : w < 0x7000) : Smb.Routine.gravityVel 0 g 0 4 w < 0x8000 := by
  unfold Smb.Routine.gravityVel; bv_decide

/-- Coming down he gets lower, and comes down still. -/
theorem down_way {a b : AirS} (h : b ∈ airWays a) (hi : airHigh a = true) (w : a.w < 0x7000) : a.p ≤ b.p ∧ b.w < 0x8000 := by
  have w8 : a.w < 0x8000 := by revert w; generalize a.w = v; bv_decide
  unfold airWays at h
  simp only [w8, ite_true, List.map_cons, List.map_nil, List.mem_singleton] at h
  subst h
  unfold airHigh at hi
  simp only [w8, ite_true, decide_eq_true_eq] at hi
  exact ⟨hi, vel_down _ _ w⟩

theorem up_way {a b : AirS} (h : b ∈ airWays a) (hi : airHigh a = true) (w : ¬ a.w < 0x8000) : b.p ≤ a.p := by
  unfold airHigh at hi
  simp only [w, ite_false, decide_eq_true_eq] at hi
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  exact hi

/-! ## The speeds -/

theorem speed_mem {v : UInt8} (h : speedOkB v = true) : v ∈ speeds := by
  refine List.mem_filter.2 ⟨List.mem_map.2 ⟨v.toNat, List.mem_range.2 v.toNat_lt, UInt8.ofNat_toNat⟩, h⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ground_sp (x : X) (lr sb ab timer coll area : UInt8) (ok : speedOkB x.v = true) (y : X) (hy : y = stepX x 0 lr area ab timer 8 sb coll) :
    (fricOk x.v y.v || fricOk 0 y.v) = true ∧ decide (25 ≤ y.xa) = fastV y.v := by
  subst hy
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  constructor <;> simp only [fastV, fricOk, speedOkB, stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at * <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem air_sp (x : X) (st lr sb ab timer coll area : UInt8) (n : st ≠ 0) (ok : speedOkB x.v = true) (y : X) (hy : y = stepX x st lr area ab timer 8 sb coll) :
    y.md = x.md ∧ ((y.v = x.v ∧ y.xa = x.xa) ∨ (fricOk x.v y.v = true ∧ decide (25 ≤ y.xa) = fastV y.v)) := by
  subst hy
  obtain ⟨v, f, face, md, xa, rs⟩ := x
  constructor <;> simp only [fastV, fricOk, speedOkB, stepX, xPhysics, animSpeed, imposeFriction, tbl3, bne] at * <;> bv_decide

/-- What the check sees of a state. -/
def seen (c : Foot) (t : Mode) : St := ⟨c.p / 16, c.x.v, c.x.md == 1, decide (25 ≤ c.x.xa), t⟩
def spOf (y : X) : Sp := (y.v, rightOf y, decide (25 ≤ y.xa))

theorem ground_mem {c : Foot} {t : Mode} (ok : speedOkB c.x.v = true) {y : X} {lr sb ab timer coll area : UInt8}
    (hy : y = stepX c.x 0 lr area ab timer 8 sb coll) : spOf y ∈ groundSp (seen c t) ∧ speedOkB y.v = true := by
  obtain ⟨h1, h2⟩ := ground_sp c.x lr sb ab timer coll area ok y hy
  have oy : speedOkB y.v = true := by
    rcases Bool.or_eq_true_iff.1 h1 with h | h <;> (unfold fricOk at h; exact (Bool.and_eq_true_iff.1 h).1)
  refine ⟨List.mem_flatMap.2 ⟨y.v, List.mem_filter.2 ⟨speed_mem oy, h1⟩, List.mem_map.2 ⟨y.md == 1, ?_, ?_⟩⟩, oy⟩
  · unfold bools; cases (y.md == 1) <;> decide
  · unfold spOf rightOf; rw [h2]

theorem air_mem {c : Foot} {t : Mode} (ok : speedOkB c.x.v = true) {y : X} {st lr sb ab timer coll area : UInt8} (n : st ≠ 0)
    (hy : y = stepX c.x st lr area ab timer 8 sb coll) : spOf y ∈ airSp (seen c t) ∧ speedOkB y.v = true := by
  obtain ⟨h0, h | ⟨h1, h2⟩⟩ := air_sp c.x st lr sb ab timer coll area n ok y hy
  · refine ⟨?_, by rw [h.1]; exact ok⟩
    have : spOf y = ((seen c t).v, dir (seen c t).v (seen c t).right, (seen c t).fast) := by
      unfold spOf rightOf seen; rw [h.1, h.2, h0]
    unfold airSp; rw [this]; exact List.mem_cons_self
  · have oy : speedOkB y.v = true := by unfold fricOk at h1; exact (Bool.and_eq_true_iff.1 h1).1
    refine ⟨List.mem_cons_of_mem _ (List.mem_map.2 ⟨y.v, List.mem_filter.2 ⟨speed_mem oy, h1⟩, ?_⟩), oy⟩
    unfold spOf rightOf seen; rw [h2, h0]

/-! ## A frame is one of the check's -/

/-- Where he is, by his height. -/
def Is (c : Foot) : Mode → Prop
  | .floor => c.st = 0 ∧ 0xB000 ≤ c.air.p ∧ c.air.p < 0xB100 ∧ c.air.w < 0x8000
  | .falls => c.st ≠ 0 ∧ 0xA500 ≤ c.air.p ∧ c.air.p < 0xB000 ∧ c.air.w < 0x8000
  | .f1 => c.st ≠ 0 ∧ c.air = f1
  | .f2 => c.st ≠ 0 ∧ c.air ∈ airWays f1
  | .s1 => c.st ≠ 0 ∧ c.air ∈ s1
  | .s2 => c.st ≠ 0 ∧ ∃ a ∈ s1, c.air ∈ airWays a

def Good (s : St) : Prop := loose s = true ∨ met.contains s = true

/-- **What holds between frames**: he is above `$A5`, or in a state of the closed set, or in one nothing is asked of. -/
def Inv (c : Foot) : Prop := speedOkB c.x.v = true ∧ (c.air.p < 0xA500 ∨ ∃ t, Is c t ∧ Good (seen c t))

/-- What a way of the check says of the height behind his routine. -/
def Fits (w : Way) (b : AirS) : Prop :=
  w.low = decide (0xA800 ≤ b.p) ∧ w.feet = decide (b.p < 0xB000) ∧ w.up = decide (0x8000 ≤ b.w) ∧
    match w.to with
    | .floor => 0xB000 ≤ b.p ∧ b.w < 0x8000
    | .falls => b.p < 0xB000 ∧ b.w < 0x8000
    | .f1 => b = f1
    | .f2 => b ∈ airWays f1
    | .s1 => b ∈ s1
    | .s2 => ∃ a ∈ s1, b ∈ airWays a

theorem not_up {w : UInt16} (h : w < 0x8000) : decide (0x8000 ≤ w) = false := decide_eq_false (by bv_decide)
theorem u16_not_lt {a b : UInt16} (h : a ≤ b) : ¬ b < a := by bv_decide
theorem u16_lt {a b : UInt16} (h : ¬ a ≤ b) : b < a := by bv_decide
theorem u16_split (a b : UInt16) : a < b ∨ b ≤ a := by bv_decide
theorem u16_low {a : UInt16} (h : a < 0xB000 → False) : 0xB000 ≤ a := by bv_decide
theorem u16_a8 {a : UInt16} (h : 0xB000 ≤ a) : 0xA800 ≤ a ∧ 0xA500 ≤ a := by bv_decide
theorem u16_a5 {a : UInt16} (h : 0xA800 ≤ a) : 0xA500 ≤ a := by bv_decide
theorem u16_b0 {a : UInt16} (h : a < 0xA800) : a < 0xB000 := by bv_decide
theorem u16_absurd {a b : UInt16} (h : a < b) (k : b ≤ a) : False := by bv_decide
theorem u16_le_lt {a b c : UInt16} (h : a ≤ b) (k : b < c) : a < c := by bv_decide

theorem beside_loose {s : St} (h : beside s.q = true) (m : s.mode = .floor ∨ s.mode = .falls) : loose s = true := by
  unfold loose; rcases m with m | m <;> rw [m] <;> exact h

theorem falls_ways {s : St} (m : s.mode = .falls) {p : Sp} (h : p ∈ airSp s) {b : AirS} (bw : b.w < 0x8000) :
    ∃ w, (p, w) ∈ ways s ∧ Fits w b := by
  have mem : ∀ x, x ∈ [(p, (⟨true, true, false, .falls⟩ : Way)), (p, ⟨false, true, false, .falls⟩), (p, ⟨true, false, false, .floor⟩)] → x ∈ ways s := by
    intro x hx; unfold ways; rw [m]; exact List.mem_flatMap.2 ⟨p, h, hx⟩
  rcases u16_split b.p 0xB000 with h | h
  · rcases u16_split b.p 0xA800 with k | k
    · exact ⟨⟨false, true, false, .falls⟩, mem _ (by simp), (decide_eq_false fun x => u16_absurd k x).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
    · exact ⟨⟨true, true, false, .falls⟩, mem _ (by simp), (decide_eq_true k).symm, (decide_eq_true h).symm, (not_up bw).symm, h, bw⟩
  · exact ⟨⟨true, false, false, .floor⟩, mem _ (by simp), (decide_eq_true (u16_a8 h).1).symm, (decide_eq_false fun x => u16_absurd x h).symm, (not_up bw).symm, h, bw⟩

/-- **His routine is one of the ways**, if it leaves him at `$A5` or more. -/
theorem moved_way {c : Foot} (inv : Inv c) {y : X} {m : Int} {b : AirS} (h : Moved c y m b)
    (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) (low : 0xA500 ≤ b.p) :
    speedOkB y.v = true ∧ m = c.p + 16 * sv y.v ∧ ∃ t w, Good (seen c t) ∧ (spOf y, w) ∈ ways (seen c t) ∧ Fits w b := by
  obtain ⟨ok, inv⟩ := inv
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases h with
  | @ground sb timer coll area s0 hy =>
    rcases inv with hi | ⟨t, is, good⟩
    · exact (u16_absurd hi low).elim
    · have t0 : t = .floor := by cases t <;> first | rfl | exact absurd s0 is.1
      subst t0
      have k := ground_mem (t := .floor) ok hy
      refine ⟨k.2, rfl, .floor, ⟨true, false, false, .floor⟩, good, List.mem_append_left _ (List.mem_map.2 ⟨_, k.1, rfl⟩), ?_⟩
      exact ⟨(decide_eq_true (u16_a8 is.2.1).1).symm, (decide_eq_false fun x => u16_absurd x is.2.1).symm, (not_up is.2.2.2).symm, is.2.1, is.2.2.2⟩
  | @jump st lr ab timer sb coll area s0 s5 p5 hy =>
    rcases inv with hi | ⟨t, is, good⟩
    · exact (u16_absurd (leap_up p5 hi _) low).elim
    · have t0 : t = .floor := by cases t <;> first | rfl | exact absurd s0 is.1
      subst t0
      have k := air_mem (t := .floor) ok s5 hy
      have l := leap_floor is.2.1 is.2.2.1 c.x.xa
      refine ⟨k.2, rfl, .floor, ⟨true, true, true, if (seen c .floor).fast then .f1 else .s1⟩, good, List.mem_append_right _ (List.mem_map.2 ⟨_, k.1, rfl⟩), ?_⟩
      show Fits ⟨true, true, true, if decide (25 ≤ c.x.xa) then .f1 else .s1⟩ _
      by_cases q : 25 ≤ c.x.xa
      · rw [ite_eq_left q] at l
        rw [decide_eq_true q, ite_eq_left rfl, l]
        exact ⟨(decide_eq_true h1).symm, (decide_eq_true h2).symm, (decide_eq_true h3).symm, rfl⟩
      · rw [ite_eq_right q] at l
        rw [decide_eq_false q, ite_eq_right (by decide)]
        have u := (H3 _ l).1
        exact ⟨(decide_eq_true u.1).symm, (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2).symm, l⟩
  | @flight b st lr ab timer sb coll area s0 s5 hi slow hy hb =>
    have down (w : c.air.w < 0x8000) := down_way hb hi (slow w)
    have go (good : Good (seen c .falls)) (w : c.air.w < 0x8000) :
        speedOkB y.v = true ∧ c.p + 16 * sv y.v = c.p + 16 * sv y.v ∧ ∃ t w, Good (seen c t) ∧ (spOf y, w) ∈ ways (seen c t) ∧ Fits w b := by
      have k := air_mem (t := .falls) ok s5 hy
      obtain ⟨w', a1, a2⟩ := falls_ways (s := seen c .falls) rfl k.1 (down w).2
      exact ⟨k.2, rfl, .falls, w', good, a1, a2⟩
    rcases inv with h | ⟨t, is, good⟩
    · by_cases w : c.air.w < 0x8000
      · exact go (.inl (beside_loose (side h low) (.inr rfl))) w
      · exact (u16_absurd (u16_le_lt (up_way hb hi w) h) low).elim
    · cases t with
      | floor => exact absurd is.1 s0
      | falls => exact go good is.2.2.2
      | f1 =>
        have k := air_mem (t := .f1) ok s5 hy
        rw [is.2] at hb
        have u := H2 b hb
        exact ⟨k.2, rfl, .f1, ⟨false, true, true, .f2⟩, good, List.mem_map.2 ⟨_, k.1, rfl⟩, (decide_eq_false fun x => u16_absurd u.2.1 x).symm,
          (decide_eq_true (u16_b0 u.2.1)).symm, (decide_eq_true u.2.2.1).symm, hb⟩
      | s1 =>
        have k := air_mem (t := .s1) ok s5 hy
        have u := (H3 _ is.2).2 b hb
        exact ⟨k.2, rfl, .s1, ⟨true, true, true, .s2⟩, good, List.mem_map.2 ⟨_, k.1, rfl⟩, (decide_eq_true u.1).symm,
          (decide_eq_true u.2.1).symm, (decide_eq_true u.2.2.1).symm, _, is.2, hb⟩
      | f2 => exact (u16_absurd ((H2 _ is.2).2.2.2 b hb) low).elim
      | s2 =>
        obtain ⟨a, ha, h2⟩ := is.2
        exact (u16_absurd (((H3 a ha).2 _ h2).2.2.2 b hb) low).elim

/-! ## The closed set -/

theorem met_facts {s : St} (h : met.contains s = true) :
    3146 * 16 ≤ s.q ∧ s.q < 3191 * 16 ∧ low s = false ∧ ∀ t ∈ succ s, Good t := by
  have k := base_ok
  unfold baseOk at k
  have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 s (Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 h))
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem seed_met {s : St} (a : 3146 * 16 ≤ s.q) (b : s.q < 3191 * 16) (c : beside s.q = true) (v : speedOkB s.v = true) (m : s.mode = .floor ∨ s.mode = .falls) :
    met.contains s = true := by
  have k := base_ok
  unfold baseOk at k
  refine List.all_eq_true.1 (Bool.and_eq_true_iff.1 k).1 s ?_
  have B : ∀ r : Bool, r ∈ bools := by decide
  obtain ⟨q, sv, r, f, md⟩ := s
  refine List.mem_flatMap.2 ⟨q, List.mem_filter.2 ⟨List.mem_map.2 ⟨(q - 3146 * 16).toNat, List.mem_range.2 (by simp only at a b; omega), by simp only at a; omega⟩, c⟩,
    List.mem_flatMap.2 ⟨sv, speed_mem v, List.mem_flatMap.2 ⟨r, B r, List.mem_flatMap.2 ⟨f, B f, ?_⟩⟩⟩⟩
  rcases m with m | m <;> (simp only at m; subst m; simp)

/-- A good state is in the closed set, or too far off to matter. -/
theorem good_cases {s : St} (g : Good s) (v : speedOkB s.v = true) :
    met.contains s = true ∨ s.mode = .f2 ∨ s.mode = .s2 ∨ ((s.mode = .floor ∨ s.mode = .falls) ∧ (s.q < 3146 * 16 ∨ 3191 * 16 ≤ s.q)) ∨
      ((s.mode = .f1 ∨ s.mode = .s1) ∧ (s.q < 3150 * 16 ∨ 3187 * 16 ≤ s.q)) := by
  rcases g with g | g
  · unfold loose at g
    cases hm : s.mode <;> rw [hm] at g
    case f2 => exact .inr (.inl rfl)
    case s2 => exact .inr (.inr (.inl rfl))
    case f1 => exact .inr (.inr (.inr (.inr ⟨.inl rfl, by simpa using g⟩)))
    case s1 => exact .inr (.inr (.inr (.inr ⟨.inr rfl, by simpa using g⟩)))
    all_goals
      by_cases a : 3146 * 16 ≤ s.q
      · by_cases b : s.q < 3191 * 16
        · exact .inl (seed_met a b g v (by rw [hm]; simp))
        · exact .inr (.inr (.inr (.inl ⟨by simp, .inr (by omega)⟩)))
      · exact .inr (.inr (.inr (.inl ⟨by simp, .inl (by omega)⟩)))
  · exact .inl g

theorem sv_small {v : UInt8} (h : speedOkB v = true) : -40 ≤ sv v ∧ sv v ≤ 40 := by
  have := List.all_eq_true.1 (show speeds.all (fun v => decide (-40 ≤ sv v ∧ sv v ≤ 40)) = true by native_decide) v (speed_mem h)
  exact of_decide_eq_true this

theorem push_small (r : Bool) (v : UInt8) : -1 ≤ (push r v).1 ∧ (push r v).1 ≤ 1 := by
  unfold push; repeat' split
  all_goals decide

theorem base_small (px : Int) (l f u : Bool) (v : UInt8) (r : Bool) : -1 ≤ (base px l f u v r).1 ∧ (base px l f u v r).1 ≤ 1 := by
  unfold base; repeat' split
  all_goals first | exact push_small _ _ | decide

/-- The state behind the collision. -/
theorem lands_is {y : X} {m : Int} {b : AirS} {c' : Foot} (l : Lands y m b c') {w : Way} (f : Fits w b) (low5 : 0xA500 ≤ b.p) :
    ∃ t, Is c' t ∧ (t = w.to ∨ t = .falls ∧ w.up = true) ∧
      (3136 ≤ m / 256 → m / 256 < 3200 → t = if w.up && !risesOn (m / 256) true then .falls else w.to) := by
  obtain ⟨_, _, _, _, l1, l2, l3, l4⟩ := l
  obtain ⟨_, _, f3, f4⟩ := f
  have up {t : Mode} (ht : w.to = t) (b8 : b.p < 0xB000) (bw : 0x8000 ≤ b.w) (is : c'.st ≠ 0 → c'.air = b → Is c' t) :
      ∃ t, Is c' t ∧ (t = w.to ∨ t = .falls ∧ w.up = true) ∧
        (3136 ≤ m / 256 → m / 256 < 3200 → t = if w.up && !risesOn (m / 256) true then .falls else w.to) := by
    have u : w.up = true := f3.trans (decide_eq_true bw)
    have r := l3 low5 b8 bw
    have bumped (k : c'.air.p = b.p ∧ c'.air.w < 0x8000) : Is c' .falls := ⟨r.1, by rw [k.1]; exact low5, by rw [k.1]; exact b8, k.2⟩
    by_cases near : 3136 ≤ m / 256 ∧ m / 256 < 3200
    · have h := l4 low5 b8 bw near.1 near.2
      cases ro : risesOn (m / 256) true <;> rw [ro] at h
      · exact ⟨.falls, bumped h, .inr ⟨rfl, u⟩, fun _ _ => by rw [u]; rfl⟩
      · exact ⟨t, is r.1 h, .inl ht.symm, fun _ _ => by rw [u, ht]; rfl⟩
    · rcases r.2 with h | h
      · exact ⟨t, is r.1 h, .inl ht.symm, fun a b => absurd ⟨a, b⟩ near⟩
      · exact ⟨.falls, bumped h, .inr ⟨rfl, u⟩, fun a b => absurd ⟨a, b⟩ near⟩
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases ht : w.to <;> rw [ht] at f4
  case floor =>
    refine ⟨.floor, l1 f4.1, .inl rfl, fun _ _ => ?_⟩
    rw [f3, not_up f4.2]; rfl
  case falls =>
    have k := l2 low5 f4.1 f4.2
    refine ⟨.falls, ⟨k.1, by rw [k.2]; exact low5, by rw [k.2]; exact f4.1, by rw [k.2]; exact f4.2⟩, .inl rfl, fun _ _ => ?_⟩
    rw [f3, not_up f4.2]; rfl
  case f1 =>
    rw [ht] at up
    exact up rfl (by rw [f4]; exact h2) (by rw [f4]; exact h3) fun a e => ⟨a, e.trans f4⟩
  case f2 =>
    rw [ht] at up
    exact up rfl (u16_b0 (H2 b f4).2.1) (H2 b f4).2.2.1 fun a e => ⟨a, by rw [e]; exact f4⟩
  case s1 =>
    rw [ht] at up
    exact up rfl (H3 b f4).1.2.1 (H3 b f4).1.2.2 fun a e => ⟨a, by rw [e]; exact f4⟩
  case s2 =>
    obtain ⟨a, ha, hb⟩ := f4
    have u := (H3 a ha).2 b hb
    rw [ht] at up
    exact up rfl u.2.1 u.2.2.1 fun z e => ⟨z, a, ha, by rw [e]; exact hb⟩

theorem stopped_md (y : X) (w : UInt8) : ((stopped y w).md == 1) = rightOf y ∧ (stopped y w).xa = y.xa := by
  refine ⟨?_, rfl⟩
  unfold rightOf dir stopped
  by_cases h : y.v = 0
  · simp [h]
  · have h2 : (y.v != 0) = true := by simpa using h
    simp only [h2, h, Bool.cond_true, ite_false]
    generalize y.v = v at *
    bv_decide

theorem far_loose {s : St} (h : s.q < 3150 * 16 ∨ 3187 * 16 ≤ s.q) : loose s = true := by
  unfold loose beside
  cases s.mode <;> simp only [Bool.or_eq_true, decide_eq_true_eq] <;> omega

theorem loose_same {s t : St} (q : t.q = s.q) (m : t.mode = s.mode) (h : loose s = true) : loose t = true := by
  unfold loose at *; rw [q, m]; exact h

theorem is_same {c c' : Foot} (s : c'.st = c.st) (a : c'.air = c.air) {t : Mode} (h : Is c t) : Is c' t := by
  cases t <;> (unfold Is at *; rw [s, a]; exact h)

/-- A frame without his routine. -/
theorem inv_idle {c c' : Foot} (inv : Inv c) (hp : c'.p = c.p) (hs : c'.st = c.st) (ha : c'.air = c.air)
    (hx : c'.x = { c.x with v := c'.x.v } ∨ c'.x = stopped c.x c'.x.v) (hv : c'.x.v = c.x.v ∨ c'.x.v = 0) : Inv c' := by
  obtain ⟨ok, inv⟩ := inv
  refine ⟨by rcases hv with h | h <;> rw [h]; exact ok; decide, ?_⟩
  rcases inv with h | ⟨t, is, good⟩
  · left; rw [ha]; exact h
  refine .inr ⟨t, is_same hs ha is, ?_⟩
  rcases good with g | g
  · exact .inl (loose_same (s := seen c t) (by show c'.p / 16 = c.p / 16; rw [hp]) rfl g)
  have go := (met_facts g).2.2.2
  have e : seen c' t = seen c t ∨ seen c' t ∈ succ (seen c t) := by
    unfold Smb.Exec.PoleBase.succ
    rcases hx with hx | hx
    · have : seen c' t = { seen c t with v := c'.x.v } := by unfold seen; rw [hp, hx]
      rw [this]
      rcases hv with h | h
      · left; rw [h]; rfl
      · right; rw [h]; exact List.mem_cons_self
    · have k := stopped_md c.x c'.x.v
      have : seen c' t = { seen c t with v := c'.x.v, right := dir (seen c t).v (seen c t).right } := by
        have k1 : (c'.x.md == 1) = rightOf c.x := by rw [hx]; exact k.1
        have k2 : c'.x.xa = c.x.xa := by rw [hx]; exact k.2
        unfold seen; rw [hp, k1, k2]; rfl
      rw [this]
      right
      rcases hv with h | h <;> rw [h]
      · exact .tail _ (.tail _ (.head _))
      · exact .tail _ (.head _)
  rcases e with e | e
  · rw [e]; exact .inr g
  · exact go _ e

/-- **The invariant goes through a frame.** -/
theorem Inv.next {c c' : Foot} (inv : Inv c) (n : Nears c c') : Inv c' := by
  cases n with
  | idle hp hs ha hx hv => exact inv_idle inv hp hs ha hx hv
  | @step y m b mv side soft l =>
    rcases u16_split b.p 0xA500 with hb | low5
    · have oy : speedOkB y.v = true := by
        cases mv with
        | ground s0 hy => exact (ground_mem (t := .floor) inv.1 hy).2
        | jump s0 s5 _ hy => exact (air_mem (t := .floor) inv.1 s5 hy).2
        | flight s0 s5 _ _ hy _ => exact (air_mem (t := .floor) inv.1 s5 hy).2
      have k := l.high hb
      exact ⟨by rcases k.2 with h | h <;> rw [h]; exact oy; decide, .inl k.1⟩
    obtain ⟨oy, em, t0, w, good, mem, fits⟩ := moved_way inv mv side low5
    obtain ⟨t, is, tt, tn⟩ := lands_is l fits low5
    obtain ⟨d1, d2, dv⟩ := l.far low5
    refine ⟨by rcases dv with h | h <;> rw [h]; exact oy; decide, .inr ⟨t, is, ?_⟩⟩
    have vs := sv_small oy
    have q' : (seen c' t).q = c'.p / 16 := rfl
    have q0 : (seen c t0).q = c.p / 16 := rfl
    rcases good_cases good inv.1 with g | g | g | ⟨_, g⟩ | ⟨g0, g⟩
    · obtain ⟨a1, a2, _, go⟩ := met_facts g
      rw [q0] at a1 a2
      have n1 : 3136 ≤ m / 256 := by omega
      have n2 : m / 256 < 3200 := by omega
      have pl := l.near low5 n1 n2
      rw [← fits.1, ← fits.2.1, ← fits.2.2.1] at pl
      have eq : (c.p / 16 + sv y.v) = m / 16 := by omega
      have ep : (c.p / 16 + sv y.v) / 16 = m / 256 := by omega
      have et := tn n1 n2
      refine go _ ?_
      unfold Smb.Exec.PoleBase.succ
      refine .tail _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨_, mem, ?_⟩)))
      generalize ho : base (m / 256) w.low w.feet w.up y.v (rightOf y) = o at pl
      obtain ⟨pp, pv⟩ := pl
      have key (stop : Bool) (hs : c'.x.v = if o.2 || stop then 0 else y.v) : after (seen c t0) (spOf y, w) stop = seen c' t := by
        have k := stopped_md y c'.x.v
        rw [← l.speeds] at k
        have e1 : (seen c t0).q + sv (spOf y).1 = m / 16 := eq
        have e2 : m / 16 / 16 = m / 256 := by omega
        have e3 : c'.p / 16 = m / 16 + 16 * o.1 := by omega
        unfold after
        simp only [e1, e2]
        show (⟨m / 16 + 16 * (base (m / 256) w.low w.feet w.up y.v (rightOf y)).1, if (base (m / 256) w.low w.feet w.up y.v (rightOf y)).2 || stop then 0 else y.v,
          rightOf y, decide (25 ≤ y.xa), if w.up && !risesOn (m / 256) true then .falls else w.to⟩ : St) = _
        rw [ho, ← hs, ← et, ← e3]
        unfold seen; rw [k.1, k.2]
      rcases pv with h | h
      · exact List.mem_map.2 ⟨false, by decide, key false (by rw [h, Bool.or_false])⟩
      · exact List.mem_map.2 ⟨true, by decide, key true (by rw [h, Bool.or_true]; rfl)⟩
    · have g : t0 = .f2 := g
      subst g; exact absurd mem (List.not_mem_nil)
    · have g : t0 = .s2 := g
      subst g; exact absurd mem (List.not_mem_nil)
    · exact .inl (far_loose (by rw [q0] at g; rw [q']; omega))
    · have hw : w.to = .f2 ∨ w.to = .s2 := by
        rcases g0 with g0 | g0
        · have g0 : t0 = .f1 := g0
          subst g0
          obtain ⟨_, _, e⟩ := List.mem_map.1 mem
          exact .inl (by rw [← (Prod.mk.inj e).2])
        · have g0 : t0 = .s1 := g0
          subst g0
          obtain ⟨_, _, e⟩ := List.mem_map.1 mem
          exact .inr (by rw [← (Prod.mk.inj e).2])
      left
      rcases tt with tt | ⟨tt, _⟩
      · rcases hw with h | h <;> (rw [tt, h]; rfl)
      · rw [tt]
        refine beside_loose ?_ (.inr rfl)
        show beside (c'.p / 16) = true
        rw [q0] at g
        unfold beside
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega

/-- What `low_grab` says of a grab at `$A5` or more, on the pole's left side: rising, at pixel 3158 or 3159. -/
structure LowGrab (m : Int) (b : AirS) : Prop where
  height : 0xA500 ≤ b.p ∧ b.p < 0xA800
  up : 0x8000 ≤ b.w
  place : m / 256 = 3158 ∨ m / 256 = 3159

theorem Inv.no_grab {c : Foot} (inv : Inv c) {y : X} {m : Int} {b : AirS} (mv : Moved c y m b)
    (side : c.air.p < 0xA500 → 0xA500 ≤ b.p → beside (c.p / 16) = true) : ¬ LowGrab m b := by
  rintro ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨oy, em, t0, w, good, mem, f1', _, f3', f4'⟩ := moved_way inv mv side h1
  have wl : w.low = false := f1'.trans (decide_eq_false fun x => u16_absurd h2 x)
  have wu : w.up = true := f3'.trans (decide_eq_true h3)
  have vs := sv_small oy
  have q0 : (seen c t0).q = c.p / 16 := rfl
  -- only the second frame of a fast jump
  have t1 : t0 = .f1 ∧ spOf y ∈ airSp (seen c t0) := by
    cases t0 with
    | f1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; exact ⟨rfl, by rw [← (Prod.mk.inj e).1]; exact hp⟩
    | f2 => exact absurd mem List.not_mem_nil
    | s2 => exact absurd mem List.not_mem_nil
    | s1 => obtain ⟨p, hp, e⟩ := List.mem_map.1 mem; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by decide)
    | floor =>
      rcases List.mem_append.1 mem with k | k <;>
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 k; rw [← (Prod.mk.inj e).2] at wl; exact absurd wl (by simp)
    | falls =>
      obtain ⟨p, hp, k⟩ := List.mem_flatMap.1 mem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
      rcases k with ⟨_, k⟩ | ⟨_, k⟩ | ⟨_, k⟩ <;> (rw [k] at wu; exact absurd wu (by decide))
  obtain ⟨rfl, air⟩ := t1
  rcases good_cases good inv.1 with g | g | g | ⟨g, _⟩ | ⟨_, g⟩
  · have k := (met_facts g).2.2.1
    have : low (seen c .f1) = true := by
      unfold low
      refine Bool.and_eq_true_iff.2 ⟨rfl, List.any_eq_true.2 ⟨_, air, ?_⟩⟩
      have e : ((seen c .f1).q + sv (spOf y).1) / 16 = m / 256 := by
        show (c.p / 16 + sv y.v) / 16 = m / 256; omega
      rw [e]; unfold inReach
      rcases h4 with h | h <;> rw [h] <;> decide
    rw [this] at k; exact absurd k (by decide)
  · exact absurd g (by intro h; cases h)
  · exact absurd g (by intro h; cases h)
  · rcases g with g | g <;> exact absurd g (by intro h; cases h)
  · rw [q0] at g; omega

/-- **Where the paths start**: beside the base block, on the floor or coming down, or anywhere above `$A5`. -/
structure Arrives (c : Foot) : Prop where
  speed : speedOkB c.x.v = true
  place : c.air.p < 0xA500 ∨ (Is c .floor ∨ Is c .falls) ∧ beside (c.p / 16) = true

theorem Arrives.inv {c : Foot} (a : Arrives c) : Inv c := by
  refine ⟨a.speed, a.place.imp id fun ⟨h, b⟩ => ?_⟩
  rcases h with h | h
  · exact ⟨_, h, .inl (beside_loose b (.inl rfl))⟩
  · exact ⟨_, h, .inl (beside_loose b (.inr rfl))⟩

/-- **On no path does his routine take him to a low grab** at pixel 3158 or 3159. -/
theorem no_low_grab {w : Nat → Foot} (start : Arrives (w 0)) {n : Nat} (path : ∀ i, i < n → Nears (w i) (w (i + 1))) {y : X} {m : Int} {b : AirS}
    (mv : Moved (w n) y m b) (side : (w n).air.p < 0xA500 → 0xA500 ≤ b.p → beside ((w n).p / 16) = true) : ¬ LowGrab m b := by
  have all : ∀ i, i ≤ n → Inv (w i) := by
    intro i
    induction i with
    | zero => intro _; exact start.inv
    | succ i ih => intro h; exact (ih (by omega)).next (path i (by omega))
  exact (all n (Nat.le_refl n)).no_grab mv side

#print axioms no_low_grab
end Smb.Level.Surface
