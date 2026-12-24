import Smb.Level.Surface.PoleMeets
import Smb.Level.Surface.PoleRound

/-!
# The collision conditions of `Walks`, for all values

`collides`: from a state at `$B15A` with the map `Base`, at pixels 3136 to 3199 and heights `$A0` to `$B4`, the collision `collided` (`bgcApply`, or the state behind
his feet where his sides find the pole) is one of `Lands`, `Falls` and `Topped`. Small, big and big crouching; every value of the speeds, of `$45` and of the
fractions.
-/
namespace Smb.Level.Surface
open Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play
open Smb.Exec.PoleBase (base risesOn beside bools base_ok)
open Smb.Bound.Opening33 (X stopped readX)
set_option maxRecDepth 12000

/-- His place in 1/256 pixel. -/
def placeR (r : Ram) : Int := (((r 0x6D).toNat * 65536 + (r 0x86).toNat * 256 + (r 0x400).toNat : Nat) : Int)
/-- The state of the abstract steps in a RAM. -/
def footOf (r : Ram) : Foot := ⟨readX r, placeR r, r 0x1D, airOf r⟩

theorem cat_ge (y s : UInt8) : ((0xA000 ≤ cat y s) = (0xA0 ≤ y)) ∧ ((0xA500 ≤ cat y s) = (0xA5 ≤ y)) ∧ ((0xA800 ≤ cat y s) = (0xA8 ≤ y)) ∧
    ((0xB000 ≤ cat y s) = (0xB0 ≤ y)) ∧ ((0x8000 ≤ cat y s) = (0x80 ≤ y)) := by
  unfold cat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (apply propext; constructor <;> intro h <;> bv_decide)
theorem cat_lt (y s : UInt8) : ((cat y s < 0xA500) = (y < 0xA5)) ∧ ((cat y s < 0xB000) = (y < 0xB0)) ∧ ((cat y s < 0xB100) = (y < 0xB1)) ∧
    ((cat y s < 0x8000) = (y < 0x80)) := by
  unfold cat
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply propext; constructor <;> intro h <;> bv_decide)

theorem u8_lt {a b : UInt8} (h : ¬ a ≤ b) : b < a := by bv_decide
theorem u8_split (a b : UInt8) : a < b ∨ b ≤ a := by bv_decide
theorem u8_absurd {a b : UInt8} (h : a < b) (k : b ≤ a) : False := by bv_decide
theorem u8_up {a : UInt8} (h : ¬ a < 0x80) : 0x80 ≤ a := by bv_decide

theorem poleY_low {x y vy hd : UInt8} (h : y < 0xA5) : poleY x y vy hd < 0xA5 := by
  unfold poleY; cases poleLands x y vy hd <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact h
  · bv_decide
theorem row_b0 {y : UInt8} (h : 0xB0 ≤ y) (k : y ≤ 0xB4) : 0xB0 ≤ y &&& 0xF0 ∧ y &&& 0xF0 < 0xB1 := by bv_decide
theorem cat_row (y s : UInt8) : cat (y &&& 0xF0) s = cat y s &&& 0xF0FF := by unfold cat; bv_decide
theorem cat_one (vy f : UInt8) : cat 1 f = 0x100 ||| (cat vy f &&& 0xFF) := by unfold cat; bv_decide
theorem bumps_up {x y vy hd : UInt8} (h : poleBump x y vy hd = true) : 0x80 ≤ vy := by
  unfold poleBump at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

/-- `base` at his pixel. -/
theorem base_at {x : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) (l f u r : Bool) (v : UInt8) :
    base (3072 + x.toNat) l f u v r = push3 (base8 x l f u v r) ∧ risesOn (3072 + x.toNat) true = !(decide (0x58 ≤ x) && decide (x ≤ 0x67)) ∧
      (beside ((3072 + x.toNat) * 16) = (decide (x < 0x54) || decide (0x6D ≤ x))) := by
  have n1 : 64 ≤ x.toNat := UInt8.le_iff_toNat_le.1 x1
  have n2 : x.toNat < 128 := UInt8.lt_iff_toNat_lt.1 x2
  have B : ∀ b : Bool, b ∈ bools := by decide
  have t (u : Bool) := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 base_bytes (x.toNat - 64)
    (List.mem_range.2 (by omega))) v.toNat (List.mem_range.2 v.toNat_lt)) l (B l)) f (B f)) u (B u)) r (B r)
  have e : ((3136 + (x.toNat - 64) : Nat) : Int) = 3072 + x.toNat := by omega
  have ex : 0x40 + (x.toNat - 64).toUInt8 = x := by
    have : (x.toNat - 64).toUInt8 = x - 0x40 := by
      apply UInt8.toNat.inj
      rw [UInt8.toNat_sub_of_le _ _ x1]
      show (x.toNat - 64) % 256 = x.toNat - 64
      omega
    rw [this]; bv_decide
  have ev : v.toNat.toUInt8 = v := UInt8.ofNat_toNat
  simp only [e, ex, ev, Bool.and_eq_true, beq_iff_eq] at t
  exact ⟨(t u).1.1, by simpa using (t true).1.2, by simpa using (t u).2⟩

theorem x_next {x : UInt8} (x1 : 0x40 ≤ x) (x2 : x < 0x80) : (x + 1).toNat = x.toNat + 1 ∧ (x - 1).toNat = x.toNat - 1 := by
  have n1 : 64 ≤ x.toNat := UInt8.le_iff_toNat_le.1 x1
  have n2 : x.toNat < 128 := UInt8.lt_iff_toNat_lt.1 x2
  exact ⟨by rw [UInt8.toNat_add]; show (x.toNat + 1) % 256 = _; omega, by rw [UInt8.toNat_sub_of_le _ _ (by bv_decide)]; rfl⟩

/-- **The collision of a step.** `y` is his speed cells behind his routine, before `$45` is set from the speed. -/
theorem collides {r : Ram} (h : Ready r) {y : X} (hx : readX r = stopped y y.v) (c : Foot) :
    Lands y (placeR r) (airOf r) (footOf (collided r)) ∧ Falls c (airOf r) (footOf (collided r)) ∧ Topped (footOf (collided r)) := by
  obtain ⟨hd, sd, box, B⟩ := h.behind
  have hd' : hd = 4 ∨ hd = 0x12 := box.imp (·.1) (·.1)
  have kp : ∀ i, i ∈ ([0x400, 0x416, 0x709, 0x70A, 0x705, 0x33, 0x45, 0x700, 0x703] : List UInt16) → collided r i = r i := by
    intro i hi; refine B.keep i ?_
    revert i; decide
  have ev : r 0x57 = y.v := congrArg X.v hx
  have er : rightOf y = (r 0x45 == 1) := by
    have a : r 0x45 = (stopped y y.v).md := congrArg X.md hx
    rw [a]; exact (stopped_md y y.v).1.symm
  have air : (footOf (collided r)).air = ⟨cat (poleY (r 0x86) (r 0xCE) (r 0x9F) hd) (r 0x416),
      cat (bif poleLands (r 0x86) (r 0xCE) (r 0x9F) hd then 0 else poleHead (r 0x86) (r 0xCE) (r 0x9F) hd)
        (bif poleLands (r 0x86) (r 0xCE) (r 0x9F) hd then 0 else r 0x433), r 0x709, r 0x70A⟩ := by
    show airOf (collided r) = _
    unfold airOf
    rw [B.y, B.vy, B.frac, kp 0x416 (by decide), kp 0x709 (by decide), kp 0x70A (by decide)]
  have vv : (footOf (collided r)).x.v = bif polePush (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd then 0 else y.v := by
    show collided r 0x57 = _; rw [B.v, ev]
  have v2 : (footOf (collided r)).x.v = y.v ∨ (footOf (collided r)).x.v = 0 := by
    rw [vv]; cases polePush (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd
    · exact .inl rfl
    · exact .inr rfl
  have st := B.st
  have n1 : 64 ≤ (r 0x86).toNat := UInt8.le_iff_toNat_le.1 h.x1
  have n2 : (r 0x86).toNat < 128 := UInt8.lt_iff_toNat_lt.1 h.x2
  have ns := (r 0x400).toNat_lt
  obtain ⟨xp, xm⟩ := x_next h.x1 h.x2
  have em : placeR r = ((3072 + (r 0x86).toNat) * 256 + (r 0x400).toNat : Int) := by
    unfold placeR; rw [h.page]; rw [show (0x0C : UInt8).toNat = 12 from rfl]; omega
  have ep : (footOf (collided r)).p = ((3072 + (poleX (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd).toNat) * 256 + (r 0x400).toNat : Int) := by
    show placeR (collided r) = _
    unfold placeR; rw [B.page, B.x, kp 0x400 (by decide)]; rw [show (0x0C : UInt8).toNat = 12 from rfl]; omega
  have em2 : placeR r / 256 = 3072 + (r 0x86).toNat := by omega
  obtain ⟨g0, g5, g8, gb, g80⟩ := cat_ge (r 0xCE) (r 0x416)
  obtain ⟨l5, lb, lb1, _⟩ := cat_lt (r 0xCE) (r 0x416)
  have w80 := (cat_ge (r 0x9F) (r 0x433)).2.2.2.2
  have wl := (cat_lt (r 0x9F) (r 0x433)).2.2.2
  -- in the block's row, below its first 5 pixels, he does not land
  have nl (a : 0xA5 ≤ r 0xCE) (b : r 0xCE < 0xB0) : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd = false := by
    rw [pole_row h.x1 h.x2 a h.y2 hd' h.dn]; exact decide_eq_false fun k => u8_absurd b k
  have stay (a : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd = false) : (footOf (collided r)).st ≠ 0 ∧
      (footOf (collided r)).air = ⟨cat (r 0xCE) (r 0x416), cat (poleHead (r 0x86) (r 0xCE) (r 0x9F) hd) (r 0x433), r 0x709, r 0x70A⟩ := by
    rw [air]
    unfold poleY
    simp only [a, Bool.cond_false, and_true]
    rw [a] at st; exact st
  have headFree (a : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd = false) : poleHead (r 0x86) (r 0xCE) (r 0x9F) hd = r 0x9F := by unfold poleHead; rw [a]; rfl
  have headHit (a : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd = true) : poleHead (r 0x86) (r 0xCE) (r 0x9F) hd = 1 := by unfold poleHead; rw [a]; rfl
  have one (f : UInt8) : cat 1 f < 0x8000 := by unfold cat; bv_decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- speeds
    show readX (collided r) = stopped y (collided r 0x57)
    have : readX (collided r) = { readX r with v := collided r 0x57 } := by
      unfold readX
      rw [kp 0x705 (by decide), kp 0x33 (by decide), kp 0x45 (by decide), kp 0x700 (by decide), kp 0x703 (by decide)]
    rw [this, hx]; rfl
  · -- high
    intro low
    have low : r 0xCE < 0xA5 := by rw [← l5]; exact low
    refine ⟨?_, v2⟩
    rw [air]; show cat _ _ < 0xA500
    rw [(cat_lt _ _).1]; exact poleY_low low
  · -- near
    intro low _ _
    have low : 0xA5 ≤ r 0xCE := by rw [← g5]; exact low
    obtain ⟨p1, p2⟩ := pole_push (v := r 0x57) (md := r 0x45) h.x1 h.x2 low h.y2 box h.dn
    have d1 : decide (0xA800 ≤ (airOf r).p) = decide (0xA8 ≤ r 0xCE) := by show decide (0xA800 ≤ cat _ _) = _; simp only [g8]
    have d2 : decide ((airOf r).p < 0xB000) = decide (r 0xCE < 0xB0) := by show decide (cat _ _ < 0xB000) = _; simp only [lb]
    have d3 : decide (0x8000 ≤ (airOf r).w) = decide (0x80 ≤ r 0x9F) := by show decide (0x8000 ≤ cat _ _) = _; simp only [w80]
    rw [em2, d1, d2, d3, er, (base_at h.x1 h.x2 _ _ _ _ _).1, ← ev]
    rw [vv, ep, em, p1, p2, ← ev]
    generalize base8 (r 0x86) (decide (0xA8 ≤ r 0xCE)) (decide (r 0xCE < 0xB0)) (decide (0x80 ≤ r 0x9F)) (r 0x57) (r 0x45 == 1) = k
    unfold push3
    by_cases k0 : k = 0
    · subst k0; exact ⟨by simp, .inl rfl⟩
    · have nk : (k != 0) = true := by simpa using k0
      by_cases k1 : k = 1
      · subst k1
        refine ⟨?_, .inl rfl⟩
        show ((3072 + ((r 0x86) - 1).toNat) * 256 + (r 0x400).toNat : Int) = _ + 256 * (-1)
        rw [xm]; omega
      · refine ⟨?_, .inl (by simp [k0, k1, nk])⟩
        simp only [k0, k1, ite_false]
        rw [xp]; omega
  · -- far
    intro _
    rw [ep, em]
    refine ⟨?_, ?_, v2⟩ <;>
    · rcases pole_x (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd with k | ⟨_, k | k⟩ <;> rw [k]
      · omega
      · rw [xm]; omega
      · rw [xp]; omega
  · -- floor
    intro low
    have low : 0xB0 ≤ r 0xCE := by rw [← gb]; exact low
    have la : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd = true := by
      rw [pole_row h.x1 h.x2 (by bv_decide) h.y2 hd' h.dn]; exact decide_eq_true low
    have rb := row_b0 low h.y2
    refine ⟨by rw [la] at st; exact st, ?_⟩
    rw [air]; unfold poleY; simp only [la, Bool.cond_true]
    exact ⟨by rw [(cat_ge _ _).2.2.2.1]; exact rb.1, by rw [(cat_lt _ _).2.2.1]; exact rb.2, by decide⟩
  · -- sinks
    intro low high dn
    have low : 0xA5 ≤ r 0xCE := by rw [← g5]; exact low
    have high : r 0xCE < 0xB0 := by rw [← lb]; exact high
    have dn : r 0x9F < 0x80 := by rw [← wl]; exact dn
    have s := stay (nl low high)
    refine ⟨s.1, ?_⟩
    have nb : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd = false := by
      cases k : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd
      · rfl
      · exact (u8_absurd dn (bumps_up k)).elim
    rw [s.2, headFree nb]; rfl
  · -- rises
    intro low high _
    have low : 0xA5 ≤ r 0xCE := by rw [← g5]; exact low
    have high : r 0xCE < 0xB0 := by rw [← lb]; exact high
    have s := stay (nl low high)
    refine ⟨s.1, ?_⟩
    rw [s.2]
    cases k : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd
    · left; rw [headFree k]; rfl
    · right; rw [headHit k]; exact ⟨rfl, one _⟩
  · -- head
    intro low high up _ _
    have low : 0xA5 ≤ r 0xCE := by rw [← g5]; exact low
    have high : r 0xCE < 0xB0 := by rw [← lb]; exact high
    have up : 0x80 ≤ r 0x9F := by rw [← w80]; exact up
    have s := stay (nl low high)
    have k := pole_head (vy := r 0x9F) h.x1 h.x2 low high hd'
    rw [decide_eq_true up, Bool.true_and] at k
    rw [em2, (base_at h.x1 h.x2 true true true true 0).2.1, ← k, s.2]
    cases k : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd
    · rw [ite_eq_left (by rfl), headFree k]; rfl
    · rw [ite_eq_right (by decide), headHit k]; exact ⟨rfl, one _⟩
  · -- Falls
    cases la : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd
    · have s := stay la
      cases k : poleBump (r 0x86) (r 0xCE) (r 0x9F) hd
      · refine .air ?_ fun z => absurd z s.1
        rw [s.2, headFree k]; rfl
      · refine .bump (by show 0x8000 ≤ cat _ _; rw [w80]; exact bumps_up k) s.1 ?_
        rw [s.2, headHit k]; unfold bumped airOf
        simp only [← cat_one]
    · refine .land (by rw [la] at st; exact st) ?_
      rw [air]; unfold poleY landed airOf
      simp only [la, Bool.cond_true, cat_row]; rfl
  · -- Topped
    intro n0 a b dn
    have la : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd = false := by
      cases k : poleLands (r 0x86) (r 0xCE) (r 0x9F) hd
      · rfl
      · rw [k] at st; exact absurd st n0
    have s := stay la
    rw [s.2] at b dn
    have b : r 0xCE < 0xA5 := by rw [← l5]; exact b
    have dn : poleHead (r 0x86) (r 0xCE) (r 0x9F) hd < 0x80 := by rw [← (cat_lt _ (r 0x433)).2.2.2]; exact dn
    rcases pole_top (v := r 0x57) (vy := r 0x9F) (md := r 0x45) h.x1 h.x2 h.y1 (by bv_decide) box with k | k | k | k
    · rw [la] at k; exact absurd k (by decide)
    · exact (u8_absurd dn k).elim
    · have := UInt8.lt_iff_toNat_lt.1 k
      have : (poleX (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd).toNat < 84 := this
      unfold beside; rw [ep]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · have := UInt8.le_iff_toNat_le.1 k
      have : 109 ≤ (poleX (r 0x86) (r 0xCE) (r 0x57) (r 0x9F) (r 0x45) hd sd).toNat := this
      unfold beside; rw [ep]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

#print axioms collides
end Smb.Level.Surface
