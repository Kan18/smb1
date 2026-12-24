import Smb.Level.Surface.PoleNinth
import Smb.Level.Surface.FairMove

/-!
# How far above the screen he can get: the potential

`High`: his height is at least `$808D00` (`tall`; the top of the screen is `$810000`), and while he rises with speed `V` it is at least `(V + 30)² / 60` lower than that: he slows down by
30 or more in each frame, so he stops before he reaches `$808D00`. So with `$B5` = 0, `$CE` is `$8D` or more.

`High.move`: his routine keeps `High`, for every pad. Nothing is asked of the level.
-/
namespace Smb.Level.Surface.Skies
open Smb Smb.Model.Play Smb.Sim Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface Smb.Level.Surface.Soon
open Smb.Bound.SpeedPlay (mvConc)
open Smb.Bound.Opening33 (source raw)

/-! ## The numbers -/

/-- Height `t` and speed `w` (above `$8000` he rises): he comes to rest at `$808D00` or lower. -/
def Climb (t w : Nat) : Prop := 0x808D00 ≤ t ∧ (0x8000 ≤ w → (65536 - w + 30) * (65536 - w + 30) ≤ 60 * (t - 0x808D00))

theorem square (V : Nat) : (V + 30) * (V + 30) = V * V + 60 * V + 900 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

/-- On the way down he only gets lower. -/
theorem Climb.falls {t w t' w' : Nat} (h : Climb t w) (ht : t ≤ t') (hw : w' < 0x8000) : Climb t' w' := ⟨Nat.le_trans h.1 ht, fun k => by omega⟩

/-- On the way up he gets slower by 30 or more, or turns. -/
theorem Climb.rises {t w t' w' : Nat} (h : Climb t w) (up : 0x8000 ≤ w) (lt : w < 65536) (ht : t' + (65536 - w) = t) (lt' : w' < 65536) (hw : w' < 0x8000 ∨ w + 30 ≤ w') : Climb t' w' := by
  have a := h.2 up
  have b := h.1
  generalize e : 65536 - w = V at *
  rw [square] at a
  refine ⟨by omega, fun k => ?_⟩
  have le : 65536 - w' + 30 ≤ V := by omega
  have := Nat.mul_le_mul le le
  omega

/-- From height `t` on he may have any speed up to `V`. -/
theorem Climb.slow {t w : Nat} (V : Nat) (lt : w < 0x8000 ∨ 65536 ≤ w + V) (h : 0x808D00 ≤ t) (room : (V + 30) * (V + 30) ≤ 60 * (t - 0x808D00)) : Climb t w :=
  ⟨h, fun k => Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) room⟩

/-! ## The bytes -/

theorem fell_down {h c m v f : UInt8} (w : v ≤ 5) (t : high24 h c m ≤ 0x81FFFF) : (fell h c m v f).toNat = (high24 h c m).toNat + (cat v f).toNat := by
  have e : fell h c m v f = high24 h c m + (cat v f).toUInt32 := by
    rw [fell_eq]; generalize high24 h c m = x at *; simp only [cat, Smb.Routine.sext16]; bv_decide
  have l : (cat v f).toUInt32 ≤ 0x5FF := by unfold cat; bv_decide
  have l := UInt32.le_iff_toNat_le.1 l
  have t := UInt32.le_iff_toNat_le.1 t
  rw [UInt16.toNat_toUInt32] at l
  simp only [show (0x5FF : UInt32).toNat = 0x5FF from by decide, show (0x81FFFF : UInt32).toNat = 0x81FFFF from by decide] at l t
  rw [e, UInt32.toNat_add, UInt16.toNat_toUInt32, Nat.mod_eq_of_lt (by omega)]

theorem fell_up {h c m v f : UInt8} (w : 0x80 ≤ v) (t : high24 h c m ≤ 0x81FFFF) (lo : 0x10000 ≤ high24 h c m) :
    (fell h c m v f).toNat + (65536 - (cat v f).toNat) = (high24 h c m).toNat := by
  have e : fell h c m v f + (0x10000 - (cat v f).toUInt32) = high24 h c m := by
    rw [fell_eq]; generalize high24 h c m = x at *; simp only [cat, Smb.Routine.sext16]; bv_decide
  have l : fell h c m v f ≤ 0x81FFFF := by
    rw [fell_eq]; generalize high24 h c m = x at *; simp only [Smb.Routine.sext16]; bv_decide
  have l := UInt32.le_iff_toNat_le.1 l
  have c' := (cat v f).toNat_lt
  have s : (0x10000 - (cat v f).toUInt32).toNat = 65536 - (cat v f).toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 (by rw [UInt16.toNat_toUInt32]; exact Nat.le_of_lt c')), UInt16.toNat_toUInt32]; rfl
  rw [show (0x81FFFF : UInt32).toNat = 0x81FFFF from by decide] at l
  rw [← e, UInt32.toNat_add, s, Nat.mod_eq_of_lt (by omega)]

theorem pull_down (g : UInt8) (w : UInt16) (h : w < 0x600) : Smb.Routine.gravityVel 0 g 0 4 w < 0x8000 := by
  unfold Smb.Routine.gravityVel; bv_decide
theorem pull_up (g : UInt8) (w : UInt16) (h : 0xFB00 ≤ w) (k : 0x1E ≤ g) :
    Smb.Routine.gravityVel 0 g 0 4 w < 0x8000 ∨ w ≤ 0xFFE1 ∧ w + 0x1E ≤ Smb.Routine.gravityVel 0 g 0 4 w := by
  unfold Smb.Routine.gravityVel; bv_decide
theorem u16_nat {a b : UInt16} (h : a ≤ 0xFFE1 ∧ a + 0x1E ≤ b) : a.toNat + 30 ≤ b.toNat := by
  have h1 := UInt16.le_iff_toNat_le.1 h.1
  have h2 := UInt16.le_iff_toNat_le.1 h.2
  rw [show (0xFFE1 : UInt16).toNat = 0xFFE1 from by decide] at h1
  rwa [UInt16.toNat_add, show (0x1E : UInt16).toNat = 30 from by decide, Nat.mod_eq_of_lt (by omega)] at h2

/-- The gravity and the speed behind one frame in the air. -/
theorem way_pull {a b : AirS} (h : b ∈ airWays a) (d : 0x1E ≤ a.d) (g : 0x1E ≤ a.g ∨ a.w = 0) :
    b.d = a.d ∧ 0x1E ≤ b.g ∧ (a.w < 0x600 → b.w < 0x8000) ∧ (0xFB00 ≤ a.w → b.w < 0x8000 ∨ a.w ≤ 0xFFE1 ∧ a.w + 0x1E ≤ b.w) := by
  have key (f : Bool) (hf : a.w < 0x8000 → f = true) : 0x1E ≤ (airMove a f).g := by
    cases f
    · rcases g with g | g
      · exact g
      · exact absurd (hf (by rw [g]; decide)) (by decide)
    · exact d
  unfold airWays at h
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  have hf' : a.w < 0x8000 → f = true := fun w => by rw [ite_eq_left w] at hf; exact List.mem_singleton.1 hf
  exact ⟨rfl, key f hf', fun w => pull_down _ _ w, fun w => pull_up _ _ w (key f hf')⟩

/-- Behind the first frame of a jump. -/
theorem leap_pull (h : UInt16) (xa : UInt8) : 0x1E ≤ (airMove (leap h xa) false).d ∧ 0x1E ≤ (airMove (leap h xa) false).g ∧ 0xFB28 ≤ (airMove (leap h xa) false).w := by
  simp only [airMove, leap, cat, jumpClass, tbl7, Smb.Routine.gravityVel, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-! ## What is carried -/

/-- **He cannot get above `$808D00`.** -/
structure High (r : Ram) : Prop where
  /-- The gravity on the way down is 30 or more, and so is that of now, unless he has no speed. -/
  pull : 0x1E ≤ r 0x70A ∧ (0x1E ≤ r 0x709 ∨ cat (r 0x9F) (r 0x433) = 0)
  speed : 0xFB ≤ r 0x9F ∨ r 0x9F < 0x80
  /-- Nobody stands above the screen. -/
  stands : r 0x1D = 0 → r 0xB5 ≠ 0
  climb : Climb (tall r).toNat (cat (r 0x9F) (r 0x433)).toNat

theorem cat_fb (a b : UInt8) : (0xFB00 ≤ cat a b) = (0xFB ≤ a) := by unfold cat; exact propext ⟨fun h => by bv_decide, fun h => by bv_decide⟩
theorem cat_80 (a b : UInt8) : (cat a b < 0x8000) = (a < 0x80) := (cat_lt a b).2.2.2
theorem cat_6 (a b : UInt8) (h : a ≤ 5) : cat a b < 0x600 := by unfold cat; bv_decide
theorem fb_80 {a : UInt8} (h : 0xFB ≤ a) : 0x80 ≤ a ∧ 0xF8 ≤ a := by bv_decide
theorem w_nat {w : UInt16} : w < 0x8000 ↔ w.toNat < 0x8000 := UInt16.lt_iff_toNat_lt
theorem page_nat8 {h c m : UInt8} (k : h ≤ 1) (n : h ≠ 0) : 0x810000 ≤ (high24 h c m).toNat := by
  have : 0x810000 ≤ high24 h c m := by unfold high24; bv_decide
  have := UInt32.le_iff_toNat_le.1 this
  rwa [show (0x810000 : UInt32).toNat = 0x810000 from by decide] at this

theorem High.congr {r r' : Ram} (h : High r) (e : ∀ i ∈ ([0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x1D] : List UInt16), r' i = r i) : High r' := by
  obtain ⟨p, s, st, c⟩ := h
  have t : tall r' = tall r := tall_congr fun i hi => e i (by revert i; decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e 0x70A (by decide), e 0x709 (by decide), e 0x9F (by decide), e 0x433 (by decide)]; exact p
  · rw [e 0x9F (by decide)]; exact s
  · rw [e 0x1D (by decide), e 0xB5 (by decide)]; exact st
  · rw [t, e 0x9F (by decide), e 0x433 (by decide)]; exact c

theorem top_byte {h c m : UInt8} (z : h = 0) (t : 0x808D00 ≤ high24 h c m) : 0x8D ≤ c := by subst z; unfold high24 at t; bv_decide

/-- **Above the screen he is at `$8D` or lower.** -/
theorem High.top {r : Ram} (h : High r) (z : r 0xB5 = 0) : 0x8D ≤ r 0xCE :=
  top_byte (m := r 0x416) z (UInt32.le_iff_toNat_le.2 h.climb.1)

/-! ## His routine -/

/-- The height behind his routine: in the air exactly, and on the ground it stays, if no jump starts. -/
theorem tall_goes {r : Ram} (d : Dry r) (n : r 0x0E ≠ 0x0B) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) :
    (r 0x1D = 0 → moveRam r 0x1D ≠ 1 → moveRam r 0xB5 = r 0xB5 ∧ tall (moveRam r) = tall r) ∧
    (r 0x1D ≠ 0 → tall (moveRam r) = fell (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433)) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x0E] : List UInt16)) : s i = source r i :=
    (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by
    rw [hs _ (by decide)]
    show jumpApply q 0x0E ≠ 0x0B
    rw [jump_frame _ _ (by decide), hq _ (by decide)]; exact n
  have M : tall (moveRam r) = tall (mvConc (xPhysApply (source r))) := tall_congr fun i hi => move_up r i (by revert i; decide)
  have stay (h : (jumpInOf q).starts = false) (i : UInt16) (hi : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : source r i = r i := by
    have e : source r = q := by
      show jumpApply q = q
      unfold jumpApply; rw [h]; rfl
    exact (congrFun e i).trans (hq i hi)
  refine ⟨fun r0 k => ?_, fun r0 => ?_⟩
  · cases hj : (jumpInOf q).starts
    · have c := stay hj
      have raw0 : mvConc (xPhysApply (source r)) = onGroundApply s := by
        unfold mvConc
        rw [phys_frame _ _ (by decide), ite_eq_left ((c 0x1D (by decide)).trans r0)]
      have g (i : UInt16) (h : i ∈ ([0xB5, 0xCE, 0x416] : List UInt16)) : mvConc (xPhysApply (source r)) i = r i := by
        rw [raw0, onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), c i (by revert i; decide)]
      exact ⟨(move_up r 0xB5 (by decide)).trans (g _ (by decide)), M.trans (tall_congr g)⟩
    · have s1 : source r 0x1D = 1 := by
        have src := jump_set q hj
        change source r = _ at src
        rw [src]; rfl
      refine absurd ?_ k
      rw [move_up r 0x1D (by decide)]
      show mvConc (xPhysApply (source r)) 0x1D = 1
      unfold mvConc
      rw [phys_frame _ _ (by decide), s1]
      exact (Falling.swim_to hE).2.trans ((hs _ (by decide)).trans s1)
  · have ns : (jumpInOf q).starts = false := by
      unfold JumpIn.starts jumpInOf
      simp only [hq 0x1D (by decide), hq 0x704 (by decide), d.swim]
      rcases st with h | h | h
      · exact absurd h r0
      · rw [h]; simp
      · rw [h]; simp
    have c := stay ns
    refine M.trans (Eq.trans ?_ (fell_congr ((hs 0xB5 (by decide)).trans (c _ (by decide))) ((hs 0xCE (by decide)).trans (c _ (by decide)))
      ((hs 0x416 (by decide)).trans (c _ (by decide))) ((hs 0x9F (by decide)).trans (c _ (by decide))) ((hs 0x433 (by decide)).trans (c _ (by decide)))))
    unfold mvConc
    rw [phys_frame _ _ (by decide), c 0x1D (by decide)]
    rcases st with h | h | h
    · exact absurd h r0
    · rw [h]; exact tall_swim hE
    · rw [h]; exact tall_set hE _

/-- **His routine keeps `High`.** -/
theorem High.move {r : Ram} (h : High r) (d : Dry r) (e8 : r 0x0E = 8) (f : Smb.Level.Fall.Falls r) (page : r 0xB5 ≤ 1) : High (moveRam r) := by
  have n : r 0x0E ≠ 0x0B := by rw [e8]; decide
  have v := vok_byte f.speed
  have pg := page_tall (c := r 0xCE) (m := r 0x416) page
  obtain ⟨g1, g2⟩ := tall_goes d n f.state
  have w' : cat (moveRam r 0x9F) (moveRam r 0x433) = (airOf (moveRam r)).w := rfl
  rcases Falling.air_goes d n f.state with ⟨r0, m0, a⟩ | ⟨r0, m1, a⟩ | ⟨r0, m, a⟩
  · obtain ⟨b, t⟩ := g1 r0 (by rw [m0]; decide)
    have ew : cat (moveRam r 0x9F) (moveRam r 0x433) = cat (r 0x9F) (r 0x433) := congrArg AirS.w a
    refine ⟨?_, ?_, fun _ => b ▸ h.stands r0, by rw [t, ew]; exact h.climb⟩
    · rw [ew, show moveRam r 0x70A = r 0x70A from congrArg AirS.d a, show moveRam r 0x709 = r 0x709 from congrArg AirS.g a]; exact h.pull
    · rw [← cat_fb _ (moveRam r 0x433), ← cat_80 _ (moveRam r 0x433), ew, cat_fb, cat_80]; exact h.speed
  · obtain ⟨p1, p2, p3⟩ := leap_pull (airOf r).p (r 0x700)
    rw [← a] at p1 p2 p3
    have near := (tall_move d e8 f.state v (by exact UInt32.le_trans (by decide) pg.1) (by exact UInt32.le_trans pg.2 (by decide))).2
    have on : 0x810000 ≤ (tall r).toNat := page_nat8 page (h.stands r0)
    have near := UInt32.le_iff_toNat_le.1 near
    have := (tall (moveRam r)).toNat_lt
    rw [UInt32.toNat_add, show (0x900 : UInt32).toNat = 0x900 from by decide] at near
    have lo : 0x80F700 ≤ (tall (moveRam r)).toNat := by omega
    refine ⟨⟨p1, .inl p2⟩, .inl ?_, fun e => absurd (m1.symm.trans e) (by decide), Climb.slow 1240 (.inr ?_) (by omega) (by omega)⟩
    · rw [← cat_fb _ (moveRam r 0x433), w']; exact UInt16.le_trans (by decide) p3
    · have := UInt16.le_iff_toNat_le.1 p3
      rw [show (0xFB28 : UInt16).toNat = 0xFB28 from by decide] at this
      rw [w']; omega
  · obtain ⟨p1, p2, p3, p4⟩ := way_pull a h.pull.1 h.pull.2
    have t := g2 r0
    have hd : 0x1E ≤ moveRam r 0x70A := by rw [show moveRam r 0x70A = r 0x70A from p1]; exact h.pull.1
    have st : moveRam r 0x1D = 0 → moveRam r 0xB5 ≠ 0 := fun e => absurd (m.symm.trans e) r0
    rcases h.speed with u | u
    · have hu : 0xFB00 ≤ (airOf r).w := by show _ ≤ cat _ _; rw [cat_fb]; exact u
      have q := p4 hu
      have c := h.climb
      have e := fell_up (h := r 0xB5) (c := r 0xCE) (m := r 0x416) (f := r 0x433) (fb_80 u).1 pg.2 (UInt32.le_trans (by decide) pg.1)
      rw [← t] at e
      have lt := (cat (r 0x9F) (r 0x433)).toNat_lt
      have up : 0x8000 ≤ (cat (r 0x9F) (r 0x433)).toNat := Nat.le_trans (by decide) (UInt16.le_iff_toNat_le.1 hu)
      refine ⟨⟨hd, .inl p2⟩, ?_, st, c.rises up lt e (UInt16.toNat_lt _) (q.imp w_nat.1 u16_nat)⟩
      rw [← cat_fb _ (moveRam r 0x433), ← cat_80 _ (moveRam r 0x433), w']
      rcases q with q | q
      · exact .inr q
      · refine .inl (UInt16.le_iff_toNat_le.2 ?_)
        have := u16_nat q; have := UInt16.le_iff_toNat_le.1 hu; omega
    · have v5 : r 0x9F ≤ 5 := v.resolve_left (by revert u; generalize r 0x9F = x; intro u; bv_decide)
      have q := p3 (cat_6 _ _ v5)
      have e := fell_down (h := r 0xB5) (c := r 0xCE) (m := r 0x416) (f := r 0x433) v5 pg.2
      refine ⟨⟨hd, .inl p2⟩, .inr (by rw [← cat_80 _ (moveRam r 0x433), w']; exact q), st, ?_⟩
      rw [t]; exact h.climb.falls (by rw [e]; exact Nat.le_add_right _ _) (w_nat.1 q)

#print axioms High.top
#print axioms High.move
end Smb.Level.Surface.Skies
