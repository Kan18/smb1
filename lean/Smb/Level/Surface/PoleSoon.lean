import Smb.Level.Surface.PoleRound
import Smb.Exec.PoleSoonFour
import Smb.Exec.PoleSoonSeven

/-!
# How soon he can hold the flagpole

`Goes` is `Walks` with two things more that the collision does: higher up than `$A5` it leaves his place alone, and near the base block it leaves in `$490` which
direction it takes from him in the next frame (`mark`). `$490` counts: with any value of it he could do the last two one frame sooner.

The paths start from any state (`Placed`) at a place in front of the block. A grab is in frame `n + 1` if `n` frames came before it.

* `any_grab_2`: 40 a frame. He holds the pole in frame 2 at the earliest from below pixel 3155.5, however high up.
* `low_grab_8`: at a height of `$A2` or more (then `$0E` goes to 5 in the same frame) in frame 8 at the earliest, from below pixel 3155.5.
* `low_grab_9`: in frame 9 at the earliest, from below pixel 3153.
-/
namespace Smb.Level.Surface.Soon
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleSoon Smb.Level.Play
open Smb.Exec.PoleRight (cells fill keys keyNo)
open Smb.Exec.PoleBase (Mode Way sv base push risesOn beside dir speedOkB bools speeds)
open Smb.Bound.Opening33 (X stepX stopped)
open Round (Sane Treads Ran)

/-! ## The steps -/

/-- `Treads` with `$490` = `k`. -/
inductive Presses (c : Foot) (k : UInt8) : X → Int → AirS → Prop
  | ground {y : X} {sb timer area : UInt8} : area ≠ 0 → c.st = 0 → y = stepX c.x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb k →
      Presses c k y (c.p + 16 * sv y.v) c.air
  | jump {y : X} {st lr ab timer sb area : UInt8} : area ≠ 0 → lr ≤ 3 → c.st = 0 → st ≠ 0 → 0x500 ≤ c.air.p →
      y = stepX c.x st lr area ab timer 8 sb k → Presses c k y (c.p + 16 * sv y.v) (airMove (leap c.air.p c.x.xa) false)
  | flight {y : X} {b : AirS} {st lr ab timer sb area : UInt8} : area ≠ 0 → lr ≤ 3 → c.st ≠ 0 → st ≠ 0 → airHigh c.air = true →
      (c.air.w < 0x8000 → c.air.w < 0x7000) → y = stepX c.x st lr area ab timer 8 sb k → b ∈ airWays c.air → Presses c k y (c.p + 16 * sv y.v) b

theorem Presses.treads {c : Foot} {k : UInt8} {y : X} {m : Int} {b : AirS} (h : Presses c k y m b) : Treads c y m b := by
  cases h with
  | ground a s e => exact .ground a s e
  | jump a l s n p e => exact .jump a l s n p e
  | flight a l s n hi w e b => exact .flight a l s n hi w e b

/-- A state between frames, with `$490`. -/
structure Spot where
  foot : Foot
  hit : UInt8

/-- **One frame.** -/
inductive Goes (s s' : Spot) : Prop
  | idle : s'.foot.p = s.foot.p → s'.foot.st = s.foot.st → s'.foot.air = s.foot.air →
      (s'.foot.x = { s.foot.x with v := s'.foot.x.v } ∨ s'.foot.x = stopped s.foot.x s'.foot.x.v) → (s'.foot.x.v = s.foot.x.v ∨ s'.foot.x.v = 0) → Goes s s'
  | step {y : X} {m : Int} {b : AirS} : Presses s.foot s.hit y m b → Lands y m b s'.foot → Falls s.foot b s'.foot → Topped s'.foot →
      (b.p < 0xA500 → s'.foot.p = m) →
      (0xA500 ≤ b.p → 3136 ≤ m / 256 → m / 256 < 3200 → (s'.hit &&& 3).toNat =
        mark (m / 256) (decide (0xA800 ≤ b.p)) (decide (b.p < 0xB000)) (decide (0x8000 ≤ b.w)) (rightOf y)) → Goes s s'

theorem Goes.walks {s s' : Spot} (h : Goes s s') : Round.Walks s.foot s'.foot := by
  cases h with
  | idle a b d e f => exact .idle a b d e f
  | step t l f p _ _ => exact .step t.treads l f p

/-- **A low grab**: rising, at a height of `$A2` to `$A4`, the middle of the pole at one of his sides. -/
structure LowHold (m : Int) (b : AirS) : Prop where
  height : 0xA200 ≤ b.p ∧ b.p < 0xA500
  up : 0x8000 ≤ b.w
  place : inReach (m / 256) = true

/-! ## The routine's results, by `$490` -/

@[irreducible] def tt : Tabs := tabs ()
@[irreducible] def rk : Array Nat := rank ()
@[irreducible] def L4 : List ByteArray := layers tt rk far 4
@[irreducible] def L7 : List ByteArray := layers tt rk farther 7

/-- The three parts of `layersOk`. -/
structure Checked (T : Nat → Int) (R : Nat) (L : List ByteArray) : Prop where
  start : ∀ s ∈ starts T R, drop T R s = true ∨ inSet rk (L[R]!) s = true
  step : ∀ r, r < R → stepOk tt rk T r (L[r + 1]!) (L[r]!) = true

theorem checked4 : tableOk tt = true ∧ Checked far 4 L4 := by
  have k : (tableOk tt && (starts far 4).all (fun s => drop far 4 s || inSet rk (L4[4]!) s) &&
      (List.range 4).all fun r => stepOk tt rk far r (L4[r + 1]!) (L4[r]!)) = true := by unfold L4 tt rk; exact four_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range] at k
  exact ⟨k.1.1, k.1.2, k.2⟩
theorem checked7 : Checked farther 7 L7 := by
  have k : (tableOk tt && (starts farther 7).all (fun s => drop farther 7 s || inSet rk (L7[7]!) s) &&
      (List.range 7).all fun r => stepOk tt rk farther r (L7[r + 1]!) (L7[r]!)) = true := by unfold L7 tt rk; exact seven_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range] at k
  exact ⟨k.1.2, k.2⟩

theorem three_and (a b : UInt8) (h : b ≤ 3) : a &&& b = (a &&& 3) &&& b := by bv_decide
theorem three_bits (k : UInt8) : k &&& 3 ∈ bits := by
  have : k &&& 3 = 0 ∨ k &&& 3 = 1 ∨ k &&& 3 = 2 ∨ k &&& 3 = 3 := by bv_decide
  rcases this with h | h | h | h <;> rw [h] <;> decide

/-- What is known of `$490`. -/
def Hit (h : Nat) (k : UInt8) : Prop := h = 4 ∨ h = (k &&& 3).toNat

theorem tab_mem {k : UInt8} {h : Nat} (kn : Hit h k) {x : LX} (hx : x ∈ keys) :
    (∀ a ∈ fineGroundAt (k &&& 3) x, a ∈ tt[h]!.1[keyNo x]!) ∧ ∀ a ∈ fineAirAt (k &&& 3) x, a ∈ tt[h]!.2[keyNo x]! := by
  have := List.all_eq_true.1 (List.all_eq_true.1 checked4.1 _ (three_bits k)) x hx
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at this
  rcases kn with rfl | rfl
  · exact ⟨fun a ha => (this.1 a ha).2, fun a ha => (this.2 a ha).2⟩
  · exact ⟨fun a ha => (this.1 a ha).1, fun a ha => (this.2 a ha).1⟩

theorem ground_at {x y : X} (ok : Sane x) {sb area timer k : UInt8} {h : Nat} (kn : Hit h k) (a : area ≠ 0)
    (hy : y = stepX x 0 (lrOf sb) area (sb &&& 0xC0) timer 8 sb k) : cells (ofX y) ∈ tt[h]!.1[keyNo (cells (ofX x))]! := by
  refine (tab_mem kn ok.key).1 _ ?_
  rw [hy, ground_any x sb timer k area a, ← stepL_eq, three_and k _ (lrOf_le _)]
  obtain ⟨z, hz, e⟩ := Round.fill_ground (ofX x) (lrOf (cls sb)) (cls sb &&& 0xC0) (tcls timer) (cls sb) ((k &&& 3) &&& lrOf (cls sb))
  refine List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨cls sb, cls_mem sb, List.mem_map.2 ⟨tcls timer, ?_, rfl⟩⟩, e⟩⟩
  rcases tcls_mem timer with h | h <;> simp [h]

theorem air_at {x y : X} (ok : Sane x) {st lr ab sb area timer k : UInt8} {h : Nat} (kn : Hit h k) (a : area ≠ 0) (l : lr ≤ 3) (n : st ≠ 0)
    (hy : y = stepX x st lr area ab timer 8 sb k) : cells (ofX y) ∈ tt[h]!.2[keyNo (cells (ofX x))]! := by
  refine (tab_mem kn ok.key).2 _ ?_
  rw [hy, air_any x st lr ab timer sb k area n a, ← stepL_eq, three_and k _ l]
  obtain ⟨z, hz, e⟩ := Round.fill_air (ofX x) lr ((k &&& 3) &&& lr)
  refine List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, List.mem_map.2 ⟨lr, ?_, rfl⟩, e⟩⟩
  have := lr_mem l; simpa using this

/-! ## Heights above `$A5` -/

/-- The row he is in: `none` is higher up than `$A5`. -/
def In (c : Foot) : Option Mode → Prop
  | none => c.air.p < 0xA500
  | some t => Is c t

/-- Rising higher up than `$A5`, he is above `$A2` behind the next movement: he is not at the top of a slow jump there. -/
def Quick (c : Foot) : Prop := c.air.p < 0xA500 → 0x8000 ≤ c.air.w → airHigh c.air = true → c.air.p + c.air.w < 0xA200

theorem tops : (∀ a ∈ airWays f1, ∀ b ∈ airWays a, b.p < 0xA200 ∧ (airHigh b = true → b.p + b.w < 0xA200)) ∧
    ∀ z ∈ s1, ∀ a ∈ airWays z, ∀ b ∈ airWays a, airHigh b = true → b.p + b.w < 0xA200 := by native_decide

theorem quick_leap (h w : UInt16) (a : 0x500 ≤ h) (b : h < 0xA500) (c : w = 0xFC00 ∨ w = 0xFB00) : (h &&& 0xFF00) + w < 0xA200 := by bv_decide
theorem leap_top {h : UInt16} (a : 0x500 ≤ h) (b : h < 0xA500) (xa : UInt8) : (airMove (leap h xa) false).p < 0xA200 := by
  have := (leap_nat xa.toNat xa.toNat_lt).2
  rw [show xa.toNat.toUInt8 = xa from UInt8.ofNat_toNat] at this
  exact quick_leap h _ a b this
theorem u16_a2 {p : UInt16} (h : p < 0xA200) : p < 0xA500 := by bv_decide
theorem row_a2 {p : UInt16} (h : p &&& 0xF00 = 0) (a : 0xA200 ≤ p) (b : p < 0xA500) : False := by bv_decide
theorem u16_below {p a : UInt16} (h : p < 0xA500) (k : p = a) (l : 0xA500 ≤ a) : False := by bv_decide

theorem high_next {a : AirS} (up : 0x8000 ≤ a.w) (hi : airHigh a = true) {t : UInt16} (h : a.p < t) : a.p + a.w < t := by
  unfold airHigh at hi
  have n : ¬ a.w < 0x8000 := fun k => u16_absurd k up
  simp only [n, ite_false, decide_eq_true_eq] at hi
  exact u16_le_lt hi h

/-- What holds of him between frames. -/
structure Placed (c : Foot) : Prop where
  sane : Sane c.x
  level : Level c
  quick : Quick c
  row : ∃ t, In c t

/-- Rising to a height of `$A5` or less. -/
theorem rises_to {c : Foot} {t : Option Mode} (is : In c t) (l : Level c) (q : Quick c) {k : UInt8} {y : X} {m : Int} {b : AirS} (mv : Presses c k y m b)
    (b5 : b.p < 0xA500) (up : 0x8000 ≤ b.w) :
    (airHigh b = true → b.p + b.w < 0xA200) ∧ (0xA200 ≤ b.p → t = some .s2) := by
  obtain ⟨⟨h1, h2, h3⟩, H2, H3⟩ := heights
  cases mv with
  | ground _ s _ => exact ⟨q b5 up, fun a => (row_a2 (l.row s) a b5).elim⟩
  | jump _ _ s _ p5 _ =>
    rcases u16_split c.air.p 0xA500 with h | h
    · have := leap_top p5 h c.x.xa
      exact ⟨fun hi => high_next up hi this, fun a => (u16_absurd this a).elim⟩
    · have fl := l.deep.elim (fun k => (row_a5 (l.row s) h k).elim) (·.2)
      have := leap_floor fl.1 fl.2 c.x.xa
      split at this
      · rw [this] at b5; exact (u16_absurd b5 (u16_a5 h1)).elim
      · exact (u16_absurd b5 (u16_a5 (H3 _ this).1.1)).elim
  | flight _ _ s _ hi slow _ hb =>
    have n : ¬ c.air.w < 0x8000 := fun w => u16_absurd (down_way hb hi (slow w)).2 up
    cases t with
    | none =>
      have := q is (u16_dn n) hi
      rw [← way_p hb] at this
      exact ⟨fun hi => high_next up hi this, fun a => (u16_absurd this a).elim⟩
    | some t =>
      cases t with
      | floor => exact absurd is.1 s
      | falls => exact absurd is.2.2.2 n
      | f1 => rw [is.2] at hb; exact (u16_absurd b5 (H2 b hb).1).elim
      | s1 => exact (u16_absurd b5 (u16_a5 ((H3 _ is.2).2 b hb).1)).elim
      | f2 =>
        have := tops.1 _ is.2 b hb
        exact ⟨this.2, fun a => (u16_absurd this.1 a).elim⟩
      | s2 =>
        obtain ⟨z, hz, h⟩ := is.2
        exact ⟨tops.2 z hz _ h b hb, fun _ => rfl⟩

theorem Quick.next {s s' : Spot} (l : Level s.foot) (q : Quick s.foot) {t : Option Mode} (is : In s.foot t) (g : Goes s s') : Quick s'.foot := by
  cases g with
  | idle _ _ ha _ _ => unfold Quick; rw [ha]; exact q
  | @step y m b mv ld f _ _ _ =>
    intro a up hi
    have e : s'.foot.air = b := by
      cases f with
      | air h _ => exact h
      | bump _ _ h => rw [h] at up; exact absurd up (by unfold bumped; simp only; bv_decide)
      | land _ h => rw [h] at up; exact absurd up (by show ¬ (0x8000 : UInt16) ≤ 0; decide)
    rw [e] at a up hi ⊢
    exact (rises_to is l q mv a up).1 hi

end Smb.Level.Surface.Soon
