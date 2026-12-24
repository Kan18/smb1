import Smb.Level.Surface.MastRun
import Smb.Level.Surface.PoleSoonHold
import Smb.Level.Surface.PolePast

/-!
# The paths by a pole in any column

His place is counted from the pole, as if it stood in column 198: `footAt P r`, `placeAt P r` (`place_eq`: that is `placeR r + 256 * (3168 - 16 P)`). With that the theorems of `PoleWalks`, `PoleFrame`, `PoleHold`, `PoleSoonHold` and `PolePast`
about one collision hold for any `P`; the abstract paths (`Treads`, `Walks`, `Goes`) know no page.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play Smb.Abs
open Smb.Bound.Opening33 (X stopped readX)
open Smb.Level.Surface.Soon (Presses LowHold From)
open Smb.Exec.PoleSoon (inReach)
set_option maxRecDepth 12000

variable {q r : Ram} {i : UInt16} {P : Nat}

abbrev moved (P : Nat) (r : Ram) : Ram := slide (shift P) r
theorem moved_stays (h : stays i = true) : moved P r i = r i := slide_stays h
def footAt (P : Nat) (r : Ram) : Foot := footOf (moved P r)
def placeAt (P : Nat) (r : Ram) : Int := placeR (moved P r)
/-- By the pole in column `P`, at any height. -/
def SiteAt (P : Nat) (r : Ram) : Prop := Site (moved P r)

theorem foot_at (r : Ram) : footAt P r = { footOf r with p := placeAt P r } := foot_of_slide r
theorem air_at : airOf (moved P r) = airOf r := congrArg Foot.air (foot_at r)
theorem read_at : readX (moved P r) = readX r := congrArg Foot.x (foot_at r)
theorem SiteAt.fair (t : SiteAt P r) (low : r 0xCE < 0xCF) : Fair r := Fair.slide (d := shift P) ⟨t.size, t.crouch, t.dry, by rw [slide_stays (by decide)]; exact low⟩

theorem word_nat (v : UInt16) : 256 * (hi v).toNat + (lo v).toNat = v.toNat := by
  have t := px_word (fun i => if i = 0x6D then hi v else lo v)
  unfold Push.px at t
  simp only [show ((0x86 : UInt16) = 0x6D) = False by decide, ite_true, ite_false] at t
  rw [word_split] at t; exact t

/-- **His place counted from the pole.** -/
theorem place_eq (lt : 16 * P < 65536) (l1 : 16 * P ≤ Push.px r + 3168) (l2 : Push.px r + 3168 < 16 * P + 65536) : placeAt P r = placeR r + 256 * (3168 - 16 * P : Int) := by
  have e : 0xC60 - shift P = (16 * P).toUInt16 := (pole_px lt).1
  have t : (word (r 0x6D) (r 0x86) + shift P).toNat = Push.px r + 3168 - 16 * P := by
    have a := px_word r
    have s : (shift P).toNat = (3168 + 65536 - 16 * P) % 65536 := by
      unfold shift; rw [UInt16.toNat_sub, show (0xC60 : UInt16).toNat = 3168 from rfl]
      show (65536 - (16 * P) % 65536 + 3168) % 65536 = _
      rw [Nat.mod_eq_of_lt lt]; congr 1; omega
    have b : Push.px r < 65536 := by rw [a]; exact UInt16.toNat_lt _
    rw [UInt16.toNat_add, ← a, s]; omega
  have q := word_nat (word (r 0x6D) (r 0x86) + shift P)
  rw [t] at q
  unfold placeAt placeR moved
  rw [slide_page, slide_x, slide_stays (i := 0x400) (by decide)]
  unfold Push.px at q l1 l2
  omega

/-! ## The state behind the collision -/

theorem moved_collided (h : Ready (moved P r) ∨ Above (moved P r)) : collided (moved P r) = moved P (collided r) := collided_slide (shift_whole P) (fair_of h).slide
theorem moved_holds (h : Ready (moved P r) ∨ Above (moved P r)) : Holds (moved P r) ↔ Holds r := holds_slide (shift_whole P) (fair_of h).slide
theorem moved_side (h : Ready (moved P r) ∨ Above (moved P r)) (st : stays i = true) : sideInput (moved P r) i = sideInput r i := by
  have := side_slide (shift_whole P) (fair_of h).slide
  unfold moved; rw [this]; exact slide_stays st

/-- `foot_same`, counted from the pole. -/
theorem foot_same_at {a b : Ram} (h : ∀ i, bgcOut i = false → a i = b i) : footAt P a = footAt P b := by
  rw [foot_at, foot_at, foot_same h]
  have e : placeAt P a = placeAt P b := by
    unfold placeAt placeR moved
    rw [slide_page, slide_x, slide_page, slide_x, slide_stays (i := 0x400) (by decide), slide_stays (i := 0x400) (by decide), h 0x6D (by decide), h 0x86 (by decide), h 0x400 (by decide)]
  rw [e]

/-- `collides_above`. -/
theorem collides_above_at (h : Above (moved P r)) {y : X} (hx : readX r = stopped y y.v) (c : Foot) :
    Lands y (placeAt P r) (airOf r) (footAt P (collided r)) ∧ Falls c (airOf r) (footAt P (collided r)) ∧ Topped (footAt P (collided r)) := by
  have k := collides_above h (read_at.trans hx) c
  rw [moved_collided (.inr h), air_at] at k; exact k

/-! ## One collision on a path -/

variable {c : Foot} {y : X}

theorem site_near_at (inv : Round.Inv c ∧ Level c) (s : SiteAt P r) (mv : Round.Treads c y (placeAt P r) (airOf r)) : Ready (moved P r) ∨ Above (moved P r) :=
  Site.near inv s (by rw [air_at]; exact mv)

/-- **`walks`**: the collision of every step is one of `Walks`. -/
theorem walks_at (inv : Round.Inv c ∧ Level c) (s : SiteAt P r) (hx : readX r = stopped y y.v) (mv : Round.Treads c y (placeAt P r) (airOf r)) : Round.Walks c (footAt P (collided r)) := by
  have k := walks inv s (read_at.trans hx) (by rw [air_at]; exact mv)
  rw [moved_collided (site_near_at inv s mv)] at k; exact k

/-- **`Holds.high`**: where he takes hold he is at `$A4` or higher up. -/
theorem holds_high_at (inv : Round.Inv c ∧ Level c) (s : SiteAt P r) (mv : Round.Treads c y (placeAt P r) (airOf r)) (h : Holds r) : sideInput r 0xCE ≤ 0xA4 := by
  have n := site_near_at inv s mv
  have k := Holds.high inv s (by rw [air_at]; exact mv) ((moved_holds n).2 h)
  rwa [moved_side n (by decide)] at k

/-- **`frame_run`** (and `walks_run`): the ROM's run of one collision on a path. -/
theorem frame_run_at (inv : Round.Inv c ∧ Level c) (s : Plain) (code : Code Slice.rom s) (pc : s.regs.pc = 0xB15A) (sp : s.regs.s = 0xF7)
    (irq : (s.regs.p &&& 4 == 0) = false) (ok : s.bad = false) (site : SiteAt P s.ram) (hx : readX s.ram = stopped y y.v) (mv : Round.Treads c y (placeAt P s.ram) (airOf s.ram)) :
    let v := ((CPU.runTo 0xB15D 1210).run s).2
    (Back s v ∧ Round.Walks c (footAt P v.ram)) ∨ (Held s v ∧ v.ram 0x0E = 4 ∧ v.ram 0x1D = 3 ∧ v.ram 0xCE ≤ 0xA4) := by
  intro v
  have n := site_near_at inv site mv
  by_cases h : Holds s.ram
  · have d : Held s v := hold_any (shift_whole P) s code pc sp irq ok n h
    exact .inr ⟨d, d.routine, d.state, by rw [d.height]; exact holds_high_at inv site mv h⟩
  · have b : Back s v := collision_at s code pc sp irq ok n h
    exact .inl ⟨b, by rw [foot_same_at b.2.2.2.2.2]; exact walks_at inv site hx mv⟩

/-! ## `PoleSoonHold` -/

/-- **`goes`.** -/
theorem goes_at {s : Soon.Spot} (inv : Round.Inv s.foot ∧ Level s.foot) (t : SiteAt P r) (hx : readX r = stopped y y.v) (mv : Presses s.foot s.hit y (placeAt P r) (airOf r)) :
    Soon.Goes s ⟨footAt P (collided r), collided r 0x490⟩ := by
  have k := Soon.goes inv t (read_at.trans hx) (by rw [air_at]; exact mv)
  rw [moved_collided (site_near_at inv t mv.treads), moved_stays (i := 0x490) (by decide)] at k; exact k

/-- **`Holds.reach`**: where he takes hold the pole is in reach. -/
theorem reach_at (at_ : At P r) (h : Holds r) : inReach (placeAt P r / 256) = true := (Holds.reach ((moved_holds at_.near).2 h) at_).2
/-- **`Holds.lowHold`.** -/
theorem low_hold_at (n : Ready (moved P r) ∨ Above (moved P r)) (h : Holds r) (l : 0xA2 ≤ sideInput r 0xCE) (top : sideInput r 0xCE ≤ 0xA4) : LowHold (placeAt P r) (airOf r) := by
  have k := Holds.lowHold ((moved_holds n).2 h) n (by rw [moved_side n (by decide)]; exact l) (by rw [moved_side n (by decide)]; exact top)
  rwa [air_at] at k

variable {w : Nat → Soon.Spot} {n : Nat}

theorem site_near_path (start : From (w 0).foot) (path : ∀ i, i < n → Soon.Goes (w i) (w (i + 1))) (t : SiteAt P r) (mv : Presses (w n).foot (w n).hit y (placeAt P r) (airOf r)) :
    Ready (moved P r) ∨ Above (moved P r) := site_near_at (Soon.inv_path start.inv path) t mv.treads
/-- **`hold_low`, `hold_8`, `hold_9`, `hold_2`**: how early he can take hold; the start is counted from the pole. -/
theorem hold_low_at (start : From (w 0).foot) (path : ∀ i, i < n → Soon.Goes (w i) (w (i + 1))) (t : SiteAt P r) (mv : Presses (w n).foot (w n).hit y (placeAt P r) (airOf r))
    (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : LowHold (placeAt P r) (airOf r) :=
  low_hold_at (site_near_path start path t mv) h low (holds_high_at (Soon.inv_path start.inv path) t mv.treads h)
theorem hold_8_at (start : From (w 0).foot) (place : (w 0).foot.p < 807808) (path : ∀ i, i < n → Soon.Goes (w i) (w (i + 1))) (t : SiteAt P r)
    (mv : Presses (w n).foot (w n).hit y (placeAt P r) (airOf r)) (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : 7 ≤ n :=
  Soon.low_grab_8 start.placed place path mv (hold_low_at start path t mv h low)
theorem hold_9_at (start : From (w 0).foot) (place : (w 0).foot.p < 807168) (path : ∀ i, i < n → Soon.Goes (w i) (w (i + 1))) (t : SiteAt P r)
    (mv : Presses (w n).foot (w n).hit y (placeAt P r) (airOf r)) (h : Holds r) (low : 0xA2 ≤ sideInput r 0xCE) : 8 ≤ n :=
  Soon.low_grab_9 start.placed place path mv (hold_low_at start path t mv h low)
theorem hold_2_at (start : From (w 0).foot) (place : (w 0).foot.p < 807808) (path : ∀ i, i < n → Soon.Goes (w i) (w (i + 1))) (t : SiteAt P r) (st : Straight (moved P r))
    (mv : Presses (w n).foot (w n).hit y (placeAt P r) (airOf r)) (h : Holds r) : 1 ≤ n :=
  Soon.any_grab_2 start.placed place path mv (reach_at ((site_near_path start path t mv).imp id fun a => ⟨a, st⟩) h)

/-! ## `PolePast` -/

theorem soft_at (d : Steer.Soft4 r) : Steer.Soft4 (moved P r) := by
  unfold Steer.Soft4 at *; rw [moved_stays (i := 0xCE) (by decide), moved_stays (i := 0x9F) (by decide)]; exact d
theorem near_soft_at (s : SiteAt P r) (d : Steer.Soft4 r) : Ready (moved P r) ∨ Above (moved P r) := Steer.near_of s (soft_at d)

/-- **`Steer.holds_at`**: at the middle of the pole's left side he takes hold of it. -/
theorem takes_at (s : SiteAt P r) (d : Steer.Soft4 r) (fl : Steer.Whole (moved P r)) (a : 808448 ≤ placeAt P r) (b : placeAt P r < 809472) (y1 : 8 ≤ r 0xCE) (y2 : r 0xCE < 0xA5) : Holds r := by
  obtain ⟨x1, x2⟩ := Steer.px_window s a b
  exact (moved_holds (near_soft_at s d)).1 (Steer.holds_at s (soft_at d) fl x1 x2 (by rw [moved_stays (i := 0xCE) (by decide)]; exact y1) (by rw [moved_stays (i := 0xCE) (by decide)]; exact y2))

/-- **`Steer.hit_still`**: higher up than `$A5` the collision leaves his place. -/
theorem hit_still_at (s : SiteAt P r) (d : Steer.Soft4 r) (y2 : r 0xCE < 0xA5) (x : r 0xCE < 0xA0 ∨ placeAt P r < 809472) : placeAt P (collided r) = placeAt P r := by
  have k := Steer.hit_still s (soft_at d) (by rw [moved_stays (i := 0xCE) (by decide)]; exact y2) (by rw [moved_stays (i := 0xCE) (by decide)]; exact x)
  rw [moved_collided (near_soft_at s d)] at k; exact k

#print axioms place_eq
#print axioms frame_run_at
#print axioms goes_at
#print axioms hold_9_at
#print axioms takes_at
end Smb.Level.Surface.Mast
