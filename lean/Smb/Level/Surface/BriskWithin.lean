import Smb.Level.Surface.BriskSoon

/-!
# From anywhere low down he is soon `Strong` or on the floor

`Within n a`: within `n` movements, whatever the pad does, he is on the floor or `Strong`. `within_low`: that is so with `n` = 50 for every height from `$97` to `$AF` and every speed, up or down, with
one of the three jumps' gravities. So of a Mario who comes from the left nothing has to be known of what he did there: not that he jumped off the floor, and not how long ago he stomped an enemy.

The check (`cover`) goes over blocks of 64 heights and 16 speeds, with both choices of the pad in each frame of the rise.
-/
namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play

def Within : Nat → AirS → Prop
  | 0, a => Strong a
  | n + 1, a => Strong a ∨ ∀ b ∈ airWays a, 0xB000 ≤ b.p ∨ Within n b

theorem Within.more : ∀ {n : Nat} {a : AirS}, Within n a → Within (n + 1) a
  | 0, _, h => .inl h
  | _ + 1, _, h => h.imp id fun h b hb => (h b hb).imp id Within.more
theorem Within.upto {n m : Nat} {a : AirS} (h : Within n a) (le : n ≤ m) : Within m a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact h
  | succ k ih => exact (ih (by omega)).more
theorem Soon.within : ∀ {n : Nat} {a : AirS}, Soon n a → Within n a
  | 0, _, h => h.elim
  | _ + 1, _, h => .inr fun b hb => (h b hb).imp id Soon.within

/-! ## Blocks of states -/

/-- `Strong` on the way up, for all heights up to `p` and all speeds up to `w`. -/
def stout (p w d : Int) : Bool := w < 0 && d * d ≤ might p w d
/-- All heights from `pl` to `ph` and all speeds from `wl` to `wh`; `g` is the force of the rise, `d` that of the fall. -/
def cover : Nat → Int → Int → Int → Int → Int → Int → Bool
  | 0, _, ph, _, wh, _, d => stout ph wh d
  | n + 1, pl, ph, wl, wh, g, d => stout ph wh d || (0 ≤ wh && lands (n + 1) pl wl) ||
      (wh < 0 && 0 ≤ pl + wl && cover n (pl + wl) (ph + wh) (wl + g) (wh + g) g d && (g == d || cover n (pl + wl) (ph + wh) (wl + d) (wh + d) d d))

theorem sq_low {a b : Int} (h0 : a ≤ 0) (h : b ≤ a) : a * a ≤ b * b := by
  have := Int.mul_le_mul (show -a ≤ -b by omega) (show -a ≤ -b by omega) (by omega) (by omega)
  rwa [Int.neg_mul_neg, Int.neg_mul_neg] at this

theorem stout_strong {a : AirS} {p w : Int} (pull : (a.g, a.d) ∈ pulls) (h : stout p w a.d.toNat = true) (hp : (a.p.toNat : Int) ≤ p) (hw : sw a.w ≤ w) : Strong a := by
  unfold stout at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have up : 0x8000 ≤ a.w := by
    refine u16_dn fun k => ?_
    rw [(sw_dn k).1] at hw; omega
  refine ⟨pull, fun k => (u16_up up k).elim, fun _ => Int.le_trans h.2 ?_⟩
  unfold might
  have d := (pulls_least pull).2.2
  have s := sq_low (a := 2 * w - a.d.toNat) (b := 2 * sw a.w - a.d.toNat) (by omega) (by omega)
  have m : 8 * (a.d.toNat : Int) * (a.p.toNat - top a.d.toNat) ≤ 8 * (a.d.toNat : Int) * (p - top a.d.toNat) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

theorem fast_strong {a : AirS} (pull : (a.g, a.d) ∈ pulls) (dn : a.w < 0x8000) (w : 0x400 ≤ a.w) : Strong a := ⟨pull, fun _ => .inl w, fun u => (u16_up u dn).elim⟩

/-- `lands` needs a fall that is not too fast; a faster one is `Strong`. -/
theorem lands_within {n : Nat} {p w : Int} {a : AirS} (h : lands n p w = true) (pull : (a.g, a.d) ∈ pulls) (lp : p ≤ a.p.toNat) (lw : w ≤ sw a.w) (hp : a.p < 0xB000) : Within n a := by
  by_cases dn : a.w < 0x8000
  · rcases u16_split a.w 0x400 with k | k
    · exact (soon_lands n p w h pull lp lw (.inr (.inl (by generalize a.w = w at *; bv_decide))) hp).within
    · exact Within.upto (n := 0) (fast_strong pull dn k) (Nat.zero_le _)
  · exact (soon_lands n p w h pull lp lw (.inl (u16_dn dn)) hp).within

theorem rise_move {a b : AirS} (h : b ∈ airWays a) (up : 0x8000 ≤ a.w) (hi : 0 ≤ (a.p.toNat : Int) + sw a.w) :
    (b.p.toNat : Int) = a.p.toNat + sw a.w ∧ sw b.w = sw a.w + b.g.toNat ∧ b.d = a.d ∧ (b.g = a.g ∨ b.g = a.d) := by
  unfold airWays at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.1 h
  obtain ⟨s, l, l'⟩ := sw_up up
  have p := a.p.toNat_lt
  have we : (airMove a f).w = a.w + (airMove a f).g.toUInt16 := (show _ = Smb.Routine.gravityVel 0 (airMove a f).g 0 4 a.w by cases f <;> rfl).trans (vel_up up)
  refine ⟨?_, by rw [we, sw_add (.inr up)], rfl, by cases f <;> simp [airMove]⟩
  rw [show (airMove a f).p = a.p + a.w by cases f <;> rfl, UInt16.toNat_add]; rw [s] at hi ⊢; omega

theorem cover_within : ∀ (n : Nat) (pl ph wl wh : Int) {a : AirS}, cover n pl ph wl wh a.g.toNat a.d.toNat = true → (a.g, a.d) ∈ pulls → pl ≤ a.p.toNat → (a.p.toNat : Int) ≤ ph →
    wl ≤ sw a.w → sw a.w ≤ wh → a.p < 0xB000 → Within n a
  | 0, _, _, _, _, _, h, pull, _, hp, _, hw, _ => stout_strong pull h hp hw
  | n + 1, pl, ph, wl, wh, a, h, pull, lp, hp, lw, hw, deep => by
    unfold cover at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (h | ⟨_, h⟩) | ⟨⟨⟨w0, pos⟩, h1⟩, h2⟩
    · exact .inl (stout_strong pull h hp hw)
    · exact lands_within h pull lp lw deep
    · refine .inr fun b hb => ?_
      have up : 0x8000 ≤ a.w := by
        refine u16_dn fun k => ?_
        rw [(sw_dn k).1] at hw; omega
      obtain ⟨e1, e2, e3, e4⟩ := rise_move hb up (by omega)
      have pb := way_pulls hb pull
      by_cases f : 0xB000 ≤ b.p
      · exact .inl f
      have fb : b.p < 0xB000 := (u16_split _ _).resolve_right f
      right
      rcases e4 with e | e
      · exact cover_within n _ _ _ _ (by rw [e, e3]; exact h1) pb (by omega) (by omega) (by rw [e2, e]; omega) (by rw [e2, e]; omega) fb
      · rcases h2 with h2 | h2
        · have e' : b.g.toNat = a.g.toNat := by rw [e]; omega
          exact cover_within n _ _ _ _ (by rw [e', e3]; exact h1) pb (by omega) (by omega) (by rw [e2, e']; omega) (by rw [e2, e']; omega) fb
        · exact cover_within n _ _ _ _ (by rw [e, e3]; exact h2) pb (by omega) (by omega) (by rw [e2, e]; omega) (by rw [e2, e]; omega) fb

/-! ## The check -/


def lowBlock (g d : UInt8) (i j : Nat) : Bool := cover 50 (0x9700 + 64 * i : Nat) (0x9700 + 64 * i + 63 : Nat) (-(16 * j : Nat) - 16) (-(16 * j : Nat) - 1) g.toNat d.toNat
theorem low_blocks : ∀ g ∈ pulls, ∀ i : Nat, i < 100 → ∀ j : Nat, j < 90 → lowBlock g.1 g.2 i j = true := by native_decide
theorem low_fast : ∀ g ∈ pulls, stout 0xB000 (-1440) g.2.toNat = true := by native_decide
theorem strong_within {a : AirS} (h : Strong a) : Within 50 a := Within.upto (n := 0) h (Nat.zero_le _)
theorem lands_still : lands 40 0x9700 0 = true := by decide +kernel

attribute [local irreducible] Within cover lands stout

/-- **From everywhere low down**, for every speed. -/
theorem within_low {a : AirS} (pull : (a.g, a.d) ∈ pulls) (lo : 0x9700 ≤ a.p) (hi : a.p < 0xB000) : Within 50 a := by
  have l := UInt16.le_iff_toNat_le.1 lo
  have h := UInt16.lt_iff_toNat_lt.1 hi
  rw [show (0x9700 : UInt16).toNat = 38656 from rfl] at l
  rw [show (0xB000 : UInt16).toNat = 45056 from rfl] at h
  by_cases dn : a.w < 0x8000
  · exact (lands_within (n := 40) (p := 0x9700) (w := 0) lands_still pull (by omega) (by rw [(sw_dn dn).1]; omega) hi).upto (by decide)
  have up := u16_dn dn
  obtain ⟨s, l1, l2⟩ := sw_up up
  by_cases v : sw a.w ≤ -1440
  · exact strong_within (stout_strong (p := 0xB000) (w := -1440) pull (low_fast _ pull) (by omega) v)
  have b := low_blocks _ pull ((a.p.toNat - 38656) / 64) (by omega) ((65535 - a.w.toNat) / 16) (by omega)
  unfold lowBlock at b
  exact cover_within 50 _ _ _ _ b pull (by omega) (by omega) (by omega) (by omega) hi

#print axioms within_low
end Smb.Level.Surface.FrontOf
