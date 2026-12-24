import Smb.Level.Surface.FlatRise
import Smb.Level.Surface.SkyClimb

/-!
# Rising near the floor: behind a jump off a row, or a few frames behind a stomp

`Lifted r`: if he rises at `$CE` = `$A2` or more, his height and speed are of the first three frames of a jump off the floor (`lifts`), or he has stomped a goomba `j` frames ago (`Soar j`).
`Rides.lifted`: a frame keeps it, wherever he is and on any map; a jump off a higher row takes him past `$A2` at once. A stomp gives him 769/256 to 4 pixels a frame, and the gravity does not
get smaller on the way up, so in `j` frames he rises by `769 (j + 1) / 2` or more, and 9 frames later he is past `$A2` or falls (`Soar.few`). He starts short of pixel 3020, so at pixel 3040
there is nothing left of it: `Lifted.footed`. Nothing is said of the stairs' last wall (column 189), and nothing is asked of his size.
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Falling (Airy Lower)

variable {r q r' : Ram} {a b : AirS} {j : Nat}

/-! ## The movement -/

theorem vel_up (g : UInt8) (w : UInt16) (h : 0x8000 ≤ w) (k : 0x8000 ≤ Smb.Routine.gravityVel 0 g 0 4 w) :
    Smb.Routine.gravityVel 0 g 0 4 w = w + g.toUInt16 ∧ w ≤ w + g.toUInt16 := by
  unfold Smb.Routine.gravityVel at *; bv_decide
theorem vel_turn (g : UInt8) (w : UInt16) (h : 0x8000 ≤ w) : 0x8000 ≤ Smb.Routine.gravityVel 0 g 0 4 w ∨ Smb.Routine.gravityVel 0 g 0 4 w < 0x100 := by
  unfold Smb.Routine.gravityVel; bv_decide

/-- One frame of a rise, in numbers. -/
theorem way_up (h : b ∈ airWays a) (hi : airHigh a = true) (w : 0x8000 ≤ a.w) (w' : 0x8000 ≤ b.w) :
    b.p.toNat + (65536 - a.w.toNat) = a.p.toNat ∧ b.w.toNat = a.w.toNat + b.g.toNat ∧ b.d = a.d ∧ (b.g = a.g ∨ b.g = a.d) := by
  have p : a.p + a.w ≤ a.p := by
    unfold airHigh at hi
    rw [ite_eq_right (UInt16.not_lt.2 w)] at hi
    simpa using hi
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  obtain ⟨e, l⟩ := vel_up _ _ w w'
  have e : (airMove a f).w = a.w + (airMove a f).g.toUInt16 := e
  have l : a.w ≤ a.w + (airMove a f).g.toUInt16 := l
  refine ⟨?_, ?_, rfl, by cases f <;> simp [airMove]⟩
  · have := UInt16.le_iff_toNat_le.1 p
    have w := UInt16.le_iff_toNat_le.1 w
    have := a.w.toNat_lt; have := a.p.toNat_lt
    show (a.p + a.w).toNat + _ = _
    simp only [UInt16.toNat_add, show (0x8000 : UInt16).toNat = 32768 from rfl] at *
    omega
  · rw [e]
    have := UInt16.le_iff_toNat_le.1 l
    have := a.w.toNat_lt; have := (airMove a f).g.toNat_lt
    simp only [UInt16.toNat_add, UInt8.toNat_toUInt16] at *
    omega

/-! ## Behind a stomp -/

/-- `j` frames behind a stomp he has risen all the time: his speed upwards is `u` = 65536 - `w`, 769 or more at the start. -/
structure Soar (j : Nat) (a : AirS) : Prop where
  turns : 769 ≤ (65536 - a.w.toNat) + j * a.g.toNat
  rise : 769 * (j + 1) + j * (65536 - a.w.toNat) + 2 * a.p.toNat ≤ 2 * 0xB000 + (65536 - a.w.toNat)
  pull : a.g ≤ a.d

theorem Soar.start (w : 0xFC00 ≤ a.w ∧ a.w ≤ 0xFCFF) (p : a.p < 0xB000) (g : a.g ≤ a.d) : Soar 0 a := by
  have w1 := UInt16.le_iff_toNat_le.1 w.1; have w2 := UInt16.le_iff_toNat_le.1 w.2; have p := UInt16.lt_iff_toNat_lt.1 p
  simp only [show (0xFC00 : UInt16).toNat = 0xFC00 from rfl, show (0xFCFF : UInt16).toNat = 0xFCFF from rfl, show (0xB000 : UInt16).toNat = 0xB000 from rfl] at *
  exact ⟨by omega, by omega, g⟩

/-- **At most 8 frames.** -/
theorem Soar.few (h : Soar j a) (p : 0xA200 ≤ a.p) : j ≤ 8 := by
  have p := UInt16.le_iff_toNat_le.1 p
  have := h.rise
  simp only [show (0xA200 : UInt16).toNat = 0xA200 from rfl] at p
  rcases Nat.lt_or_ge 8 j with k | k
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_one_mul i] at this; omega
  · exact k

theorem Soar.next (h : Soar j a) (p : 0xA200 ≤ a.p) (w : 0x8000 ≤ a.w) (hi : airHigh a = true) (m : b ∈ airWays a) (w' : 0x8000 ≤ b.w) : Soar (j + 1) b := by
  obtain ⟨e1, e2, e3, e4⟩ := way_up m hi w w'
  have k := h.few p
  have g := UInt8.le_iff_toNat_le.1 h.pull
  have := h.turns; have := h.rise
  have := b.w.toNat_lt
  have gg : a.g.toNat ≤ b.g.toNat ∧ b.g ≤ b.d := by
    rcases e4 with e | e <;> rw [e, e3]
    · exact ⟨Nat.le_refl _, h.pull⟩
    · exact ⟨g, UInt8.le_refl _⟩
  have gb := gg.1
  refine ⟨?_, ?_, gg.2⟩
  all_goals
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## One run -/

/-- **How he can rise near the floor.** The place bounds how long ago the stomp was: he was short of pixel 3020 behind it. -/
def Lifted (r : Ram) : Prop := r 0xB5 = 1 → Rising r → airOf r ∈ lifts ∨ ∃ j : Nat, placeR r < 773120 + 640 * j ∧ Soar j (airOf r)

theorem lifts_pull : ∀ a ∈ lifts, a.g ≤ a.d := by native_decide
theorem Lifted.pull (h : Lifted r) (one : r 0xB5 = 1) (up : Rising r) : (airOf r).g ≤ (airOf r).d :=
  (h one up).elim (lifts_pull _) fun ⟨_, _, k⟩ => k.pull

/-- `Tread.sinks` says nothing of `r'`, and some `r'` there always is. -/
theorem Rides.tread (g : Rides r q r') : ∃ x, Tread r q x := by
  refine ⟨fun a => if a = 0x1D then 0 else if a = 0xCE then (if 0xB0 ≤ q 0xCE then 0xB0 else q 0xCE) else q a, g.sink, g.moves, g.air, ⟨rfl, rfl, ?_⟩, fun _ h _ _ => ⟨rfl, ?_⟩⟩
  · show (if 0xB0 ≤ q 0xCE then 0xB0 else q 0xCE) ≤ q 0xCE
    split
    · assumption
    · exact UInt8.le_refl _
  · show (if 0xB0 ≤ q 0xCE then 0xB0 else q 0xCE) = 0xB0
    rw [ite_eq_left h]

/-- **Near the floor behind his movement** he was on the screen before it. -/
theorem Rides.shown (g : Rides r q r') (one : q 0xB5 = 1) (high : 0xA200 ≤ (airOf q).p) : r 0xB5 = 1 := by
  by_cases o : r 0xB5 = 1
  · exact o
  · have := g.sink.enters o one
    generalize (airOf q).p = p at *; exfalso; bv_decide

/-- Rising near the floor behind his movement: a jump off the floor, or he did so before it. -/
theorem Rides.comes (g : Rides r q r') (h : r 0xB5 = 1 → Grounded r) (one : q 0xB5 = 1) (up : 0x8000 ≤ (airOf q).w) (high : 0xA200 ≤ (airOf q).p) :
    airOf q ∈ lifts ∨ (Rising r ∧ airHigh (airOf r) = true ∧ airOf q ∈ airWays (airOf r)) := by
  have o := g.shown one high
  obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
  have G := h o
  generalize airOf q = b at *
  generalize placeR q = m at mv
  cases mv with
  | ground _ s _ => exact (u16_absurd (by rw [show (footOf r).air.w = 0 from (g.air.row s).2]; decide) up).elim
  | jump _ _ s _ p5 _ => exact .inl (leap_low_lift (g.air.row s).1 p5 (G.floor s) _ high)
  | flight _ _ s _ hi slow _ way =>
    by_cases d : (footOf r).air.w < 0x8000
    · exact (u16_absurd (down_way way hi (slow d)).2 up).elim
    · have hp : 0xA200 ≤ (footOf r).air.p := by
        have := up_way way hi d
        generalize (footOf r).air.p = p at *; generalize b.p = p' at *; bv_decide
      exact .inr ⟨⟨s, u16_dn d, hp⟩, hi, way⟩

/-- **In front of a stomp near the floor** the gravity is not larger than it will be: he fell, or came up as `Lifted` says. -/
theorem Rides.pull (g : Rides r q r') (h : r 0xB5 = 1 → Grounded r) (L : Lifted r) (one : q 0xB5 = 1) (w : 0x100 ≤ (airOf q).w) (high : 0xA200 ≤ (airOf q).p) :
    (airOf q).g ≤ (airOf q).d := by
  have o := g.shown one high
  by_cases d : (airOf q).w < 0x8000
  · obtain ⟨y, _, mv⟩ := presses_at (g.moves o) g.sink.move one
    generalize airOf q = b at *
    generalize placeR q = m at mv
    cases mv with
    | ground _ s _ => exact (u16_absurd (by rw [show (footOf r).air.w = 0 from (g.air.row s).2]; decide) w).elim
    | jump _ _ s _ p5 _ => exact (u16_absurd d (UInt16.le_trans (by decide) (Skies.leap_pull _ _).2.2)).elim
    | flight _ _ s _ hi slow _ way =>
      unfold airWays at way
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 way
      by_cases d' : (footOf r).air.w < 0x8000
      · rw [ite_eq_left d'] at hf
        rw [List.mem_singleton.1 hf]; exact UInt8.le_refl _
      · rcases vel_turn (airMove (footOf r).air f).g _ (u16_dn d') with k | k
        · exact (u16_absurd d k).elim
        · exact (u16_absurd k w).elim
  · rcases g.comes h one (u16_dn d) high with k | ⟨up, hi, way⟩
    · exact lifts_pull _ k
    · obtain ⟨_, _, e3, e4⟩ := way_up way hi up.2.1 (u16_dn d)
      rw [e3]
      rcases e4 with e | e <;> rw [e]
      · exact L.pull o up
      · exact UInt8.le_refl _

private theorem fc_word (b : UInt8) : 0xFC00 ≤ cat 0xFC b ∧ cat 0xFC b ≤ 0xFCFF := by unfold cat; constructor <;> bv_decide
private theorem one_word {a b : UInt8} (h : 1 ≤ a) : 0x100 ≤ cat a b := by unfold cat; bv_decide

/-- **One run keeps `Lifted`**, at every place and on any map. -/
theorem Rides.lifted (g : Rides r q r') (h : r 0xB5 = 1 → Grounded r) (L : Lifted r) (ground : r' 0xB5 = 1 → Grounded r') (gain : placeR r' ≤ placeR r + 640) :
    Lifted r' := by
  intro one' up
  have one : q 0xB5 = 1 := g.low.1.symm.trans one'
  rcases g.rises with U | ⟨far, S⟩
  · obtain ⟨x, t⟩ := g.tread
    have e : airOf r' = airOf q := U one (UInt8.lt_of_le_of_lt (cat_b5 _ _ (t.sinks h one).1) (by decide)) up
    have hu := up.2
    rw [e] at hu ⊢
    rcases g.comes h one hu.1 hu.2 with k | ⟨up0, hi, way⟩
    · exact .inl k
    · rcases L (g.shown one hu.2) up0 with k | ⟨j, p, k⟩
      · exact .inl (lifts_next k up0.2.1 hi way hu.2)
      · exact .inr ⟨j + 1, by omega, k.next up0.2.2 up0.2.1 hi way hu.1⟩
  · have hp : 0xA200 ≤ (airOf q).p := by
      refine UInt16.le_trans up.2.2 ?_
      show cat (r' 0xCE) (r' 0x416) ≤ cat (q 0xCE) (q 0x416)
      rw [g.low.2.1]; exact cat_mono _ _ _ g.low.2.2
    have k := g.pull h L one (one_word S.fell) hp
    refine .inr ⟨0, by omega, .start ?_ ((ground one').air up.1) ?_⟩
    · show 0xFC00 ≤ cat (r' 0x9F) (r' 0x433) ∧ cat (r' 0x9F) (r' 0x433) ≤ 0xFCFF
      rw [S.up]; exact fc_word _
    · show r' 0x709 ≤ r' 0x70A
      rw [S.pull.1, S.pull.2]; exact k

/-- **From pixel 3040 on that is `Footed`.** -/
theorem Lifted.footed (L : Lifted r) (ground : r 0xB5 = 1 → Grounded r) (place : 3040 * 256 ≤ placeR r) : Footed r := by
  refine ⟨ground, fun one up => (L one up).resolve_right ?_⟩
  rintro ⟨j, p, k⟩
  have := k.few up.2.2
  omega

#print axioms Rides.lifted
#print axioms Lifted.footed
end Smb.Level.Surface.Soon
