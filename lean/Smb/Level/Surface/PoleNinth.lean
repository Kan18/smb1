import Smb.Level.Surface.ApproachSane

/-!
# The ninth run from pixel 3155, from the RAM

`grab_ninth` puts together `at_pole` and `ram_hold_9`. Two things are proved here instead of asked for:

* `soft_of`: he comes at most 4 pixels into the floor, from `Grounded` at the start of the frame.
* `on_screen`: in the eight runs before a grab at `$A2` or lower he is not above the screen. A run takes him down by at most 6 pixels (`tall_move`), and it is 160 pixels (`$A0`; the collision itself may move him a little).
-/
namespace Smb.Level.Surface.Soon
open Smb Smb.Model.Play Smb.Sim Smb.Sim.SideClimb Smb.Level Smb.Level.Fall Smb.Level.Play Smb.Level.Stride Smb.Level.Surface
open Smb.Bound.SpeedPlay (mvConc grav_frame fric_frame)
open Smb.Bound.Opening33 (X source raw)
open Smb.Bound.SpeedLink (hc)

/-! ## Into the floor -/

theorem soft_air {c : Foot} {k : UInt8} {y : X} {m : Int} {b : AirS} (f : Fair c.air) (row : c.st = 0 → c.air.p &&& 0xF00 = 0 ∧ c.air.w = 0)
    (g : (c.st ≠ 0 → c.air.p < 0xB000) ∧ (c.st = 0 → c.air.p < 0xB100)) (mv : Presses c k y m b) : b.p < 0xB500 ∧ (0xB000 ≤ b.p → b.w < 0x8000) := by
  cases mv with
  | ground _ s _ => exact ⟨u16_b5 (g.2 s), fun _ => by rw [(row s).2]; decide⟩
  | jump _ _ s _ p5 _ =>
    have low : (airMove (leap c.air.p c.x.xa) false).p < 0xB000 := by
      rcases u16_split c.air.p 0xA500 with h | h
      · exact u16_a5b (leap_up p5 h _)
      · rcases u16_split c.air.p 0xB000 with k | k
        · exact (row_a5 (row s).1 h k).elim
        · have := leap_floor k (g.2 s) c.x.xa
          split at this
          · rw [this]; exact heights.1.2.1
          · exact (heights.2.2 _ this).1.2.1
    exact ⟨u16_b05 low, fun h => (u16_absurd low h).elim⟩
  | flight _ _ s _ hi slow _ way =>
    by_cases d : c.air.w < 0x8000
    · refine ⟨?_, fun _ => (down_way way hi (slow d)).2⟩
      rw [way_p way]; exact fall_soft (f.short d) d (g.1 s)
    · have low := u16_le_lt (up_way way hi d) (g.1 s)
      exact ⟨u16_b05 low, fun h => (u16_absurd low h).elim⟩

theorem soft_of {r q : Ram} (M : Moves r) (a : AgreeM q (moveRam r)) (up : q 0xB5 = 1) (f : Falling.Airy r) (g : Grounded r) : Soft q := by
  obtain ⟨y, _, mv⟩ := presses_at M a up
  obtain ⟨h1, h2⟩ := soft_air (c := footOf r) f.fair f.row ⟨g.air, g.floor⟩ mv
  refine ⟨cat_b5 _ _ h1, fun k => ?_⟩
  have := h2 (by show 0xB000 ≤ cat _ _; rw [(cat_ge _ _).2.2.2.1]; exact k)
  rw [← (cat_lt (q 0x9F) (q 0x433)).2.2.2]; exact this

/-! ## Above the screen -/

def high24 (b c m : UInt8) : UInt32 := (((b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + 0x800000) &&& 0xFFFFFF
/-- His height with the page `$B5`, in 1/256 pixel, downwards; the top of the screen is at `$810000`, and above it he has less. -/
def tall (r : Ram) : UInt32 := high24 (r 0xB5) (r 0xCE) (r 0x416)

/-- In one run: down by at most 6 pixels, up by at most 8. -/
def Near24 (a b : UInt32) : Prop := b ≤ a + 0x600 ∧ a ≤ b + 0x900

/-- The height behind `gravApply`, from the cells it reads. -/
def fell (h c m v f : UInt8) : UInt32 :=
  let pos := (((h.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF
  high24 (pos >>> 16).toUInt8 (pos >>> 8).toUInt8 pos.toUInt8

theorem fell_eq (h c m v f : UInt8) :
    fell h c m v f = (high24 h c m + Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16)) &&& 0xFFFFFF := by
  unfold fell
  generalize Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16) = d
  have e (p : UInt32) : high24 ((p &&& 0xFFFFFF) >>> 16).toUInt8 ((p &&& 0xFFFFFF) >>> 8).toUInt8 (p &&& 0xFFFFFF).toUInt8 = (p + 0x800000) &&& 0xFFFFFF := by
    unfold high24; bv_decide
  refine (e _).trans ?_
  unfold high24
  generalize ((h.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| m.toUInt32) = x
  rw [show x + d + 0x800000 = x + 0x800000 + d by ac_rfl]
  generalize x + 0x800000 = y
  bv_decide

theorem sext_small (v f : UInt8) (w : v ≤ 5) : Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16) ≤ (0x5FF : UInt32) := by
  unfold Smb.Routine.sext16; bv_decide

theorem sext_neg (v f : UInt8) (w : 0xF8 ≤ v) : (0xFFFFF800 : UInt32) ≤ Smb.Routine.sext16 ((v.toUInt16 <<< 8) ||| f.toUInt16) := by
  unfold Smb.Routine.sext16; bv_decide

theorem near_down {t d : UInt32} (h : d ≤ 0x5FF) (lo : 0x2000 ≤ t) (hi : t ≤ 0xFFE000) : Near24 t ((t + d) &&& 0xFFFFFF) := by
  unfold Near24; constructor <;> bv_decide

theorem near_up {t u d : UInt32} (h : 0xFFFFF800 ≤ d) (lo : 0x2000 ≤ t) (hi : t ≤ 0xFFE000) (a : u ≤ t) (b : t ≤ u + 0xFF) :
    Near24 t ((u + d) &&& 0xFFFFFF) := by
  unfold Near24; constructor <;> bv_decide

theorem fell_near (h c m v f : UInt8) (w : 0xF8 ≤ v ∨ v ≤ 5) (lo : 0x2000 ≤ high24 h c m) (hi : high24 h c m ≤ 0xFFE000) :
    Near24 (high24 h c m) (fell h c m v f) := by
  rw [fell_eq]
  rcases w with w | w
  · exact near_up (sext_neg v f w) lo hi (UInt32.le_refl _) (by generalize high24 h c m = t at *; bv_decide)
  · exact near_down (sext_small v f w) lo hi

/-- Where a jump starts his height loses its fraction, and the movement takes him up. -/
theorem leap_near (h c m v f : UInt8) (w : 0xF8 ≤ v) (lo : 0x2000 ≤ high24 h c m) (hi : high24 h c m ≤ 0xFFE000) :
    Near24 (high24 h c m) (fell h c 0 v f) := by
  rw [fell_eq]
  exact near_up (sext_neg v f w) lo hi (by unfold high24; bv_decide) (by unfold high24; bv_decide)

theorem tall_congr {r r' : Ram} (h : ∀ i ∈ ([0xB5, 0xCE, 0x416] : List UInt16), r' i = r i) : tall r' = tall r := by
  unfold tall; rw [h 0xB5 (by decide), h 0xCE (by decide), h 0x416 (by decide)]

theorem fell_congr {h h' c c' m m' v v' f f' : UInt8} (a : h = h') (b : c = c') (d : m = m') (e : v = v') (g : f = f') : fell h c m v f = fell h' c' m' v' f' := by
  rw [a, b, d, e, g]

theorem tall_grav (r : Ram) : tall (gravApply r) = fell (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) := rfl

theorem tall_air {r : Ram} (n : r 0x0E ≠ 0x0B) : tall (airApply r) = fell (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) := by
  let r1 := if r 0x0C = 0 then r else fricApply (r 0x0C) r
  let r2 := (mphApply r1).set 0x6FF (mphOf r1).a
  have k (i : UInt16) (h : i ∉ ([0x705, 0x57, 0x700, 0x400, 0x86, 0x6D, 0x6FF] : List UInt16)) : r2 i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [r2]
    rw [Ram.set_ne _ _ h.2.2.2.2.2.2, mphApply_frame _ _ h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1]
    simp only [r1]; split
    · rfl
    · exact fric_frame _ _ _ h.1 h.2.1 h.2.2.1
  have e : airApply r = gravApply r2 := by
    show gravApply (if r 0x0E = 0x0B then r2.set 0x709 0x28 else r2) = _
    rw [ite_eq_right n]
  rw [e]
  exact (tall_grav r2).trans (fell_congr (k 0xB5 (by decide)) (k 0xCE (by decide)) (k 0x416 (by decide)) (k 0x9F (by decide)) (k 0x433 (by decide)))

theorem tall_set {r : Ram} (n : r 0x0E ≠ 0x0B) (v : UInt8) :
    tall (airApply (Ram.set r 0x709 v)) = fell (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) := by
  have k (i : UInt16) (h : i ≠ 0x709) : Ram.set r 0x709 v i = r i := Ram.set_ne _ _ h
  exact (tall_air (by rw [k _ (by decide)]; exact n)).trans
    (fell_congr (k 0xB5 (by decide)) (k 0xCE (by decide)) (k 0x416 (by decide)) (k 0x9F (by decide)) (k 0x433 (by decide)))

theorem tall_swim {r : Ram} (n : r 0x0E ≠ 0x0B) : tall (jumpSwimApply r) = fell (r 0xB5) (r 0xCE) (r 0x416) (r 0x9F) (r 0x433) := by
  have e : jumpSwimApply r = airApply (jsPreApply r) := rfl
  rw [e]
  by_cases h : airFall r = true
  · have k : jsPreApply r = Ram.set r 0x709 (r 0x70A) := ite_eq_left h
    rw [k]; exact tall_set n _
  · have k : jsPreApply r = r := ite_eq_right h
    rw [k]; exact tall_air n

theorem vok_byte {v f d : UInt8} (h : vOk v f d = true) : 0xF8 ≤ v ∨ v ≤ 5 := by unfold vOk at h; bv_decide

theorem jump_up (xa : UInt8) : 0xF8 ≤ tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 xa) := by
  simp only [jumpClass, tbl7]; bv_decide

theorem near_self (a : UInt32) (hi : a ≤ 0xFFE000) : Near24 a a := by unfold Near24; constructor <;> bv_decide

/-- **The movement takes him down by at most 6 pixels**, wherever he is: nothing is asked of `$B5` but that the 24 bits do not go round. -/
theorem tall_move {r : Ram} (d : Dry r) (h8 : r 0x0E = 8) (st : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2) (v : 0xF8 ≤ r 0x9F ∨ r 0x9F ≤ 5)
    (lo : 0x2000 ≤ tall r) (hi : tall r ≤ 0xFFE000) : Near24 (tall r) (tall (moveRam r)) := by
  let q : Ram := crouchApply (ctrlInApply r)
  have hq (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : q i = r i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [q, crouchApply, ctrlInApply]
  let s := Ram.set (xPhysApply (source r)) 0x789 0x18
  have hs (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x0E] : List UInt16)) : s i = source r i := by
    refine (Ram.set_ne _ _ (by revert i; decide)).trans (phys_frame _ _ (by revert i; decide))
  have hE : s 0x0E ≠ 0x0B := by
    rw [hs _ (by decide)]
    show jumpApply q 0x0E ≠ 0x0B
    rw [jump_frame _ _ (by decide), hq _ (by decide), h8]; decide
  have M : tall (moveRam r) = tall (mvConc (xPhysApply (source r))) := tall_congr fun i hi => move_up r i (by revert i; decide)
  have air (h : source r 0x1D = 1 ∨ source r 0x1D = 2) :
      tall (moveRam r) = fell (source r 0xB5) (source r 0xCE) (source r 0x416) (source r 0x9F) (source r 0x433) := by
    refine M.trans (Eq.trans ?_ (fell_congr (hs 0xB5 (by decide)) (hs 0xCE (by decide)) (hs 0x416 (by decide)) (hs 0x9F (by decide)) (hs 0x433 (by decide))))
    unfold mvConc
    rw [phys_frame _ _ (by decide)]
    rcases h with h | h <;> rw [h]
    · exact tall_swim hE
    · exact tall_set hE _
  cases hj : (jumpInOf q).starts
  · have e : source r = q := by
      show jumpApply q = q
      unfold jumpApply; rw [hj]; rfl
    have c (i : UInt16) (h : i ∈ ([0xCE, 0x416, 0x9F, 0x433, 0x1D, 0xB5, 0x704, 0x0E, 0x70E, 0x700] : List UInt16)) : source r i = r i :=
      (congrFun e i).trans (hq i h)
    rcases st with s0 | s1
    · have : tall (moveRam r) = tall r := by
        rw [M]
        have s0' : source r 0x1D = 0 := by rw [e, hq _ (by decide)]; exact s0
        have raw0 : mvConc (xPhysApply (source r)) = onGroundApply s := by
          unfold mvConc
          rw [phys_frame _ _ (by decide), ite_eq_left s0']
        rw [raw0]
        exact tall_congr fun i hi => by
          rw [onGroundApply_keep _ _ (by revert i; decide), hs i (by revert i; decide), e, hq i (by revert i; decide)]
      rw [this]; exact near_self _ hi
    · rw [(air (by rw [c 0x1D (by decide)]; exact s1)).trans
        (fell_congr (c 0xB5 (by decide)) (c 0xCE (by decide)) (c 0x416 (by decide)) (c 0x9F (by decide)) (c 0x433 (by decide)))]
      exact fell_near _ _ _ _ _ v lo hi
  · have eo : jumpStart (jumpInOf q) = ⟨tbl7 0x00 0x00 0x00 0x00 0x00 0x80 0x00 (jumpClass 0 0 (q 0x700)),
        tbl7 0x20 0x20 0x1E 0x28 0x28 0x0D 0x04 (jumpClass 0 0 (q 0x700)), tbl7 0x70 0x70 0x60 0x90 0x90 0x0A 0x09 (jumpClass 0 0 (q 0x700)),
        tbl7 0xFC 0xFC 0xFC 0xFB 0xFB 0xFE 0xFF (jumpClass 0 0 (q 0x700)), if q 0x754 = 0 then 0x01 else 0x80⟩ := by
      unfold jumpStart
      simp only [jumpInOf, hq 0x704 (by decide), d.swim, jumpClass_dry, ne_eq, not_true_eq_false, false_and, ite_false]
    have e : source r = _ := jump_set q hj
    have k1 : source r 0x1D = 1 := by rw [e]; rfl
    have kB : source r 0xB5 = r 0xB5 := (jump_frame _ _ (by decide)).trans (hq _ (by decide))
    have kC : source r 0xCE = r 0xCE := (jump_frame _ _ (by decide)).trans (hq _ (by decide))
    have k4 : source r 0x416 = 0 := by rw [e]; rfl
    have k9 : source r 0x9F = (jumpStart (jumpInOf q)).ySpeed := by rw [e]; rfl
    rw [(air (.inl k1)).trans (fell_congr kB kC k4 (k9.trans (congrArg JumpOut.ySpeed eo)) rfl)]
    exact leap_near _ _ _ _ _ (jump_up _) lo hi

theorem page_tall {h c m : UInt8} (k : h ≤ 1) : 0x800000 ≤ high24 h c m ∧ high24 h c m ≤ 0x81FFFF := by unfold high24; constructor <;> bv_decide
theorem tall_page {h c m : UInt8} (k : h ≤ 1) (t : 0x810000 ≤ high24 h c m) : h = 1 := by unfold high24 at t; bv_decide
theorem tall_low {h c m : UInt8} (k : h = 1) (t : 0xA000 ≤ cat c m) : 0x81A000 ≤ high24 h c m := by unfold high24; unfold cat at t; bv_decide

theorem cat_a0 (a b : UInt8) (h : 0xA0 ≤ a) : 0xA000 ≤ cat a b := by unfold cat; bv_decide
theorem nat_lt {a : UInt32} (h : 0x81A000 ≤ a) : 0x81A000 ≤ a.toNat := by
  have := UInt32.le_iff_toNat_le.1 h
  rwa [show (0x81A000 : UInt32).toNat = 0x81A000 from by decide] at this
theorem nat_top {a : UInt32} (h : a ≤ 0x81FFFF) : a.toNat ≤ 0x81FFFF := by
  have := UInt32.le_iff_toNat_le.1 h
  rwa [show (0x81FFFF : UInt32).toNat = 0x81FFFF from by decide] at this
theorem nat_page {a : UInt32} (h : 0x810000 ≤ a.toNat) : 0x810000 ≤ a :=
  UInt32.le_iff_toNat_le.2 (by rw [show (0x810000 : UInt32).toNat = 0x810000 from by decide]; exact h)
theorem nat_add {a b : UInt32} (h : b ≤ a + 0x600) (t : a.toNat ≤ 0x81FFFF) : b.toNat ≤ a.toNat + 0x600 := by
  have := UInt32.le_iff_toNat_le.1 h
  rwa [UInt32.toNat_add, show (0x600 : UInt32).toNat = 0x600 from by decide, Nat.mod_eq_of_lt (by omega)] at this

/-- What the height needs in a run: nothing about the screen but that he is not below it, and that nothing behind the movement sets him lower. -/
structure Sink (r q : Ram) : Prop where
  dry : Dry r
  engine : r 0x0E = 8
  state : r 0x1D = 0 ∨ r 0x1D = 1 ∨ r 0x1D = 2
  speed : 0xF8 ≤ r 0x9F ∨ r 0x9F ≤ 5
  move : AgreeM q (moveRam r)
  page : r 0xB5 ≤ 1
  page' : q 0xB5 ≤ 1

theorem Sink.step {r q : Ram} (s : Sink r q) : tall q ≤ tall r + 0x600 := by
  have p := page_tall (c := r 0xCE) (m := r 0x416) s.page
  have e : tall q = tall (moveRam r) := tall_congr fun i hi => s.move i (by revert i; decide)
  have := (tall_move s.dry s.engine s.state s.speed (UInt32.le_trans (by decide) p.1) (UInt32.le_trans p.2 (by decide))).1
  rw [e]; exact this

/-- **In the eight runs before a grab at `$A2` or lower he is on the screen.** -/
theorem on_screen {w p : Nat → Ram} {n : Nat} (small : n ≤ 8) (sink : ∀ i, i ≤ n → Sink (w i) (p i)) (keep : ∀ i, i < n → tall (w (i + 1)) ≤ tall (p i))
    (one : p n 0xB5 = 1) (low : 0xA000 ≤ cat (p n 0xCE) (p n 0x416)) : ∀ i, i ≤ n → w i 0xB5 = 1 ∧ p i 0xB5 = 1 := by
  have top := nat_lt (tall_low (c := p n 0xCE) (m := p n 0x416) one low)
  have up (i : Nat) (hi : i ≤ n) : (tall (p i)).toNat ≤ (tall (w i)).toNat + 0x600 :=
    nat_add (sink i hi).step (nat_top (page_tall (c := w i 0xCE) (m := w i 0x416) (sink i hi).page).2)
  have back : ∀ k, k ≤ n → 0x81A000 ≤ (tall (p (n - k))).toNat + 0x600 * k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, Nat.mul_zero, Nat.add_zero]; exact top
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := up (n - k) (by omega)
      have c := UInt32.le_iff_toNat_le.1 (keep (n - (k + 1)) (by omega))
      rw [show n - (k + 1) + 1 = n - k by omega] at c
      omega
  intro i hi
  have a := back (n - i) (by omega)
  rw [show n - (n - i) = i by omega] at a
  have b := up i hi
  exact ⟨tall_page (sink i hi).page (nat_page (a := tall (w i)) (by omega)), tall_page (sink i hi).page' (nat_page (a := tall (p i)) (by omega))⟩

/-! ## Together -/

/-- **From below pixel 3153 he takes hold of the pole at `$A2` or lower in the ninth run at the earliest**, from the RAM: `at0` is what `at_pole` gives, and it, `Frame` and `Moves`
are asked for only on the screen: whoever starts above it does not get down to `$A2` in eight runs. -/
theorem grab_ninth {w p : Nat → Ram} {n : Nat} (place : placeR (w 0) < 807168) (at0 : w 0 0xB5 = 1 → placeR (w 0) < 802688 ∨ From (footOf (w 0)))
    (sink : ∀ i, i ≤ n → Sink (w i) (p i)) (keep : ∀ i, i < n → tall (w (i + 1)) ≤ tall (p i))
    (path : ∀ i, i < n → w i 0xB5 = 1 → p i 0xB5 = 1 → Frame (w i) (p i) (w (i + 1))) (M : w n 0xB5 = 1 → Moves (w n))
    (air : Falling.Airy (w n)) (g : Grounded (w n)) (t : Site (p n)) (h : Holds (p n)) (low : 0xA2 ≤ sideInput (p n) 0xCE) : 8 ≤ n := by
  refine Nat.le_of_not_lt fun small => ?_
  -- the collision may move him, but not from above `$A0` to `$A2`
  have ce : 0xA0 ≤ p n 0xCE := by
    rcases u8_split (p n 0xCE) 0xA0 with k | k
    · have b : Above (p n) := ⟨t.high, t.page, t.x1, t.x3, k, t.spring, t.size, t.crouch, t.dry, t.screen, t.live, t.engine⟩
      exact (u8_absurd (by have := b.beside.y; bv_decide : sideInput (p n) 0xCE < 0xA2) low).elim
    · exact k
  have s := on_screen (by omega) sink keep t.screen (cat_a0 _ _ ce)
  have path' := fun i hi => path i hi (s i (by omega)).1 (s i (by omega)).2
  have M' := M (s n (Nat.le_refl n)).1
  have a := (sink n (Nat.le_refl n)).move
  have soft := soft_of M' a t.screen air g
  rcases at0 (s 0 (Nat.zero_le n)).1 with f | f
  · exact absurd (ram_hold_far (by omega) path' M' a t soft h low) (by omega)
  · exact absurd (ram_hold_9 f place path' M' a t (fun _ => soft) h low) (by omega)

#print axioms on_screen
#print axioms grab_ninth
end Smb.Level.Surface.Soon
