import Smb.Level.Surface.PoleNinth
import Smb.Level.Surface.UnitFrame

/-!
# The RAMs of `grab_ninth`, one frame after the other

`Real s q r'`: a frame that is not paused, with `s` at his routine, `q` at his collision and `r'` behind it, as `grab_ninth` asks for it. `Trail k r`: `k` such frames ago he was
below pixel 3153, and they lead to `r` (`TrailBelow m`: below the place `m`). `Trail.paused` and `Trail.next` carry it on, `Trail.grab` is `grab_ninth` at its end.
`hit_height`, `hit_place`: what the collision by the pole does to his height and his place.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play Smb.Level.Fall
open Smb.Level.Surface.Soon
open Smb.Exec.PoleBase (sv)
open Smb.Bound.SpeedLink (hc speedOk)

/-! ## The collision by the pole -/

theorem high_row (b c m : UInt8) : high24 b (c &&& 0xF0) m ≤ high24 b c m := by unfold high24; bv_decide

theorem poleY_or (x y vy hd : UInt8) : poleY x y vy hd = y &&& 0xF0 ∨ poleY x y vy hd = y := by
  unfold poleY; cases poleLands x y vy hd <;> simp

variable {r s q v : Ram}

theorem above_same (h : Above q) {i : UInt16} (h1 : i ≠ 0x490) (h2 : i ≠ 0x9F) (h3 : i ≠ 0x1D) : collided q i = q i :=
  (h.behind h1).trans ((h.air.2.2.keeps h2).trans (bgcPre_other q h3 h1))

/-- **The collision never sets him lower.** -/
theorem hit_height (s : Site q) (d : Soft4 q) : tall (collided q) ≤ tall q := by
  rcases near_of s d with h | h
  · obtain ⟨hd, sd, _, b⟩ := h.behind
    unfold tall
    rw [b.keep 0xB5 (by decide), b.keep 0x416 (by decide), b.y]
    rcases poleY_or (q 0x86) (q 0xCE) (q 0x9F) hd with e | e <;> rw [e]
    · exact high_row _ _ _
    · exact UInt32.le_refl _
  · rw [tall_congr fun i hi => above_same h (by revert i; decide) (by revert i; decide) (by revert i; decide)]
    exact UInt32.le_refl _

/-- He is not pushed to the right, or he does not move forward and it is a pixel. -/
def Pushes (q e : Ram) : Prop := placeR e ≤ placeR q ∨ ((q 0x57 = 0 ∨ 0x80 ≤ q 0x57) ∧ placeR e ≤ placeR q + 256)

theorem back_speed (v : UInt8) (h : ((v - 1) &&& 0x80 != 0) = true) : v = 0 ∨ 0x80 ≤ v := by
  rw [bne_iff_ne] at h; bv_decide

theorem poleX_or (x y v vy md hd sd : UInt8) : poleX x y v vy md hd sd = x ∨ poleX x y v vy md hd sd = x - 1 ∨
    (poleX x y v vy md hd sd = x + 1 ∧ (v = 0 ∨ 0x80 ≤ v)) := by
  unfold poleX polePush
  cases poleStops x y vy hd || poleSide x (poleY x y vy hd) sd != 0 <;> cases poleWall x y vy md hd sd == 1 <;>
    simp only [Bool.true_and, Bool.false_and, Bool.cond_true, Bool.cond_false, true_or]
  · cases h : (v - 1) &&& 0x80 != 0 <;> simp only [Bool.cond_true, Bool.cond_false, true_or]
    exact .inr (.inr ⟨trivial, back_speed v h⟩)
  · cases v &&& 0x80 == 0 <;> simp

theorem hit_place (s : Site q) (d : Soft4 q) : Pushes q (collided q) := by
  rcases near_of s d with h | h
  · obtain ⟨hd, sd, _, b⟩ := h.behind
    have n := x_next s.x1 s.x2
    unfold Pushes placeR
    rw [b.page, s.page, b.keep 0x400 (by decide), b.x]
    rcases poleX_or (q 0x86) (q 0xCE) (q 0x57) (q 0x9F) (q 0x45) hd sd with e | e | ⟨e, k⟩ <;> rw [e]
    · exact .inl (Int.le_refl _)
    · left; rw [n.2]; omega
    · exact .inr ⟨k, by rw [n.1]; omega⟩
  · have e (i : UInt16) (h1 : i ≠ 0x490) (h2 : i ≠ 0x9F) (h3 : i ≠ 0x1D) := above_same h h1 h2 h3
    left; unfold placeR
    rw [e 0x6D (by decide) (by decide) (by decide), e 0x86 (by decide) (by decide) (by decide), e 0x400 (by decide) (by decide) (by decide)]
    exact Int.le_refl _

theorem place_same {a b : Ram} (h : ∀ i ∈ pathCells, b i = a i) : placeR b = placeR a := congrArg (Foot.p ∘ Spot.foot) (spot_congr h)

theorem Pushes.same {e e' : Ram} (h : Pushes q e) (k : ∀ i ∈ pathCells, e' i = e i) : Pushes q e' := by
  unfold Pushes at *; rw [place_same k]; exact h

theorem Pushes.most {e : Ram} (h : Pushes q e) : placeR e ≤ placeR q + 256 := by rcases h with h | h <;> omega

theorem sv_back {v : UInt8} (h : v = 0 ∨ 0x80 ≤ v) : sv v ≤ 0 := by
  unfold Exec.PoleBase.sv
  rcases h with rfl | h
  · decide
  · have := UInt8.le_iff_toNat_le.1 h
    have := v.toNat_lt
    simp only [show (0x80 : UInt8).toNat = 128 from rfl] at *
    rw [ite_eq_right (by rw [UInt8.lt_iff_toNat_lt]; show ¬ v.toNat < 128; omega)]
    omega

/-- **With a push he does not gain more than 40/16 pixels.** -/
theorem Pushes.gain {e : Ram} (h : Pushes q e) (d : Dry s) (sp : speedOk (s 0x57) = true) (ed : Stride.edge (hc s) = true) (wo : (hc s).L < 0xFF00)
    (i : Inside s) (a : AgreeM q (moveRam s)) : placeR e ≤ placeR s + 640 := by
  obtain ⟨v, p, _⟩ := place_move d.spring sp ed wo i
  have p : placeR q = placeR s + 16 * sv (Stride.speed s) := (place_same fun i hi => a i (path_mcell i hi)).trans p
  have v : q 0x57 = Stride.speed s := (a 0x57 (by decide)).trans v
  have m := (sv_16 _ (Stride.speed_ok (r := s) sp)).2.1.2
  rcases h with h | ⟨b, h⟩
  · omega
  · have := sv_back b
    rw [v] at this; omega

/-! ## A frame -/

/-- **One frame that is not paused**, as `grab_ninth` asks for it. -/
structure Real (s q r' : Ram) : Prop where
  sink : Sink s q
  keep : tall r' ≤ tall q
  frame : s 0xB5 = 1 → q 0xB5 = 1 → Soon.Frame s q r'

/-- What of a state between two frames the path sees. -/
def Alike (r r' : Ram) : Prop := r' 0xB5 = r 0xB5 ∧ ∀ i ∈ pathCells, r' i = r i

theorem Alike.refl (r : Ram) : Alike r r := ⟨rfl, fun _ _ => rfl⟩
theorem Alike.trans {a b c : Ram} (h : Alike a b) (h' : Alike b c) : Alike a c := ⟨h'.1.trans h.1, fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem Alike.tall {a b : Ram} (h : Alike a b) : tall b = tall a := by
  unfold Soon.tall; rw [h.1, h.2 0xCE (by decide), h.2 0x416 (by decide)]
theorem Same.alike (h : Same r s) : Alike r s := ⟨h _ (by decide), fun i hi => h i (by revert i; decide)⟩

/-- What comes between two frames changes nothing of it. -/
theorem Real.then {r' r'' : Ram} (h : Real s q r') (e : Alike r' r'') : Real s q r'' where
  sink := h.sink
  keep := by rw [e.tall]; exact h.keep
  frame a b := by
    have f := h.frame a b
    have p := place_same e.2
    exact ⟨f.moves, f.move, f.site, fun n i hi => (e.2 i hi).trans (f.back n i hi), by rw [p]; exact f.gain, by rw [p]; exact f.push⟩

/-! ## The frames from pixel 3155 -/

/-- Where the count starts, below the place `m`, as `at_pole` gives it. A late jump off the stairs may have him above the screen there; then nothing is said of his state. -/
def BeginsBelow (m : Int) (r : Ram) : Prop := placeR r < m ∧ (r 0xB5 = 1 → placeR r < 802688 ∨ From (footOf r))
/-- Below pixel 3153. -/
def Begins (r : Ram) : Prop := BeginsBelow 807168 r

/-- **`k` frames that are not paused ago he was where the count starts**, below the place `m`, and they lead to `r`. -/
def TrailBelow (m : Int) (k : Nat) (r : Ram) : Prop :=
  ∃ w p : Nat → Ram, BeginsBelow m (w 0) ∧ (∀ i, i < k → Real (w i) (p i) (w (i + 1))) ∧ Alike (w k) r

/-- From below pixel 3153. -/
def Trail (k : Nat) (r : Ram) : Prop := TrailBelow 807168 k r

variable {m : Int} {k : Nat} {r' : Ram}

theorem TrailBelow.start (h : BeginsBelow m r) : TrailBelow m 0 r := ⟨fun _ => r, fun _ => r, h, fun _ h => absurd h (Nat.not_lt_zero _), Alike.refl r⟩

theorem Trail.start (h : Begins r) : Trail 0 r := TrailBelow.start h

/-- A paused frame. -/
theorem TrailBelow.paused (h : TrailBelow m k r) (e : Alike r r') : TrailBelow m k r' := by
  obtain ⟨w, p, b, f, a⟩ := h
  exact ⟨w, p, b, f, a.trans e⟩

/-- The path with its last state read at his routine. -/
theorem TrailBelow.at_routine (h : TrailBelow m k r) (e : Alike r s) :
    ∃ w p : Nat → Ram, BeginsBelow m (w 0) ∧ (∀ i, i < k → Real (w i) (p i) (w (i + 1))) ∧ w k = s := by
  obtain ⟨w, p, b, f, a⟩ := h
  refine ⟨fun i => if i = k then s else w i, p, ?_, fun i hi => ?_, ite_eq_left rfl⟩
  · by_cases z : 0 = k
    · subst z
      have x := spot_congr (a.trans e).2
      have x1 : placeR s = placeR (w 0) := congrArg (Foot.p ∘ Spot.foot) x
      have x2 : footOf s = footOf (w 0) := congrArg Spot.foot x
      simp only [ite_true]
      unfold BeginsBelow; rw [x1, x2, (a.trans e).1]; exact b
    · simp only [z, ite_false]; exact b
  · have n : i ≠ k := by omega
    simp only [n, ite_false]
    by_cases l : i + 1 = k
    · simp only [l, ite_true]
      have g := f i hi
      rw [l] at g
      exact g.then (a.trans e)
    · simp only [l, ite_false]; exact f i hi

/-- **One more frame.** -/
theorem TrailBelow.next (h : TrailBelow m k r) (e : Alike r s) (f : Real s q r') : TrailBelow m (k + 1) r' := by
  obtain ⟨w, p, b, g, l⟩ := h.at_routine e
  refine ⟨fun i => if i = k + 1 then r' else w i, fun i => if i = k then q else p i, ?_, fun i hi => ?_, ?_⟩
  · simp only [show ¬ 0 = k + 1 by omega, ite_false]; exact b
  · by_cases z : i = k
    · subst z
      simp only [show ¬ i = i + 1 by omega, ite_true, ite_false, l]; exact f
    · simp only [show ¬ i = k + 1 by omega, show ¬ i + 1 = k + 1 by omega, z, ite_false]; exact g i (by omega)
  · simp only [ite_true]; exact Alike.refl r'

/-- **The frame of the grab**, with `s` at his routine and `q` at his collision. -/
structure Grabs (s q : Ram) : Prop where
  sink : Sink s q
  moves : s 0xB5 = 1 → Moves s
  air : Falling.Airy s
  ground : Grounded s
  site : Site q
  holds : Holds q

theorem Trail.paused (h : Trail k r) (e : Alike r r') : Trail k r' := TrailBelow.paused h e
theorem Trail.next (h : Trail k r) (e : Alike r s) (f : Real s q r') : Trail (k + 1) r' := TrailBelow.next h e f

/-- **At `$A2` or lower on the screen he takes hold in the ninth frame at the earliest.** -/
theorem Trail.grab (h : Trail k r) (e : Alike r s) (g : Grabs s q) (low : 0xA2 ≤ sideInput q 0xCE) : 8 ≤ k := by
  obtain ⟨w, p, b, f, l⟩ := TrailBelow.at_routine h e
  have pk (i : Nat) (hi : i < k) : (if i = k then q else p i) = p i := ite_eq_right (by omega)
  have pe : (if k = k then q else p k) = q := ite_eq_left rfl
  refine grab_ninth (w := w) (p := fun i => if i = k then q else p i) b.1 b.2 (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_) (by rw [l]; exact g.moves)
    (by rw [l]; exact g.air) (by rw [l]; exact g.ground) (by simp only [ite_true]; exact g.site) (by simp only [ite_true]; exact g.holds)
    (by simp only [ite_true]; exact low)
  · by_cases z : i = k
    · subst z; simp only [ite_true, l]; exact g.sink
    · simp only [z, ite_false]; exact (f i (by omega)).sink
  · simp only [pk i hi]; exact (f i hi).keep
  · simp only [pk i hi]; exact (f i hi).frame

#print axioms hit_height
#print axioms hit_place
#print axioms Trail.next
#print axioms Trail.grab
end Smb.Level.Surface.Steer
