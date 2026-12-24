import Smb.Level.Surface.HeldStep
import Smb.Level.Surface.PoleFront

/-!
# In front of the pole's base block, one step in which the right edge of the screen may hold him

`Front.takes`: `Front.next` for `Round.Takes`. The edge takes a pixel at least, so he comes at most 1.5 pixels further, and less than nothing if he was slow; and held on his way to the right he faces the
block, which then does not push him to the right.
-/

/-! ## The numbers of 1-1

Places are in 1/256 pixel. -/

/-- Pixel 3136: the first column of the map by the pole. -/
local notation "columns" => 802816
/-- Pixel 3158: the pole is in his reach. -/
local notation "touch" => 808448
/-- Pixel 3160. -/
local notation "past" => 808960
/-- Pixel 3161: no further behind the collision. -/
local notation "behind" => 809216
/-- Pixel 3162: the middle of the pole. -/
local notation "mast" => 809472

namespace Smb.Level.Surface.FrontOf
open Smb.Level.Surface
open Smb.Model.Play Smb.Exec.Launch Smb.Exec.PoleBase Smb.Level.Play
open Smb.Bound.Opening33 (X stepX stopped)

/-- Standing still and facing right he is not pushed to the right, left of pixel 3160. -/
theorem _root_.Smb.Level.Surface.Lands.not_right {y : X} {m : Int} {b : AirS} {c : Foot} (h : Lands y m b c) (low : 0xA500 ≤ b.p) (lo : columns ≤ m) (hi : m < past)
    (v : y.v = 0) (r : rightOf y = true) : c.p ≤ m := by
  have n := (h.near low (by omega) (by omega)).1
  rw [base_left (by omega), v, r, show push true 0 = (-1, true) from rfl] at n
  split at n
  · rw [n]; show m + 256 * (-1) ≤ m; omega
  · split at n
    · rw [n]; show m + 256 * (-1) ≤ m; omega
    · rw [n]; show m + 256 * 0 ≤ m; omega

/-- **A frame in front of the base block**, with or without the edge. -/
theorem Front.takes {c c' : Foot} (h : Front c) (inv : Round.Inv c) (l : Level c) (br : Brisk c) (hi : c.p < mast) {y : X} {m : Int} {b : AirS} (tk : Round.Takes c y m b)
    (ld : Lands y m b c') (lo : columns ≤ m) (low : 0xA500 ≤ b.p) : Front c' ∧ m < past ∧ c'.p < behind := by
  cases tk with
  | free mv => exact h.next inv l br hi mv ld lo low
  | @held z n k mv e k1 k4 pm near =>
  obtain ⟨em, s40, s2⟩ := treads_speed inv.1 mv
  have src := h.source l hi inv mv low
  have mb : m < past := by
    rcases src with s | ⟨_, bk, s, _⟩
    · omega
    · have := bk.sv; omega
  obtain ⟨pos, neg⟩ := ld.left low lo mb
  -- a push to the right only if his speed was not to the right
  have pl : c'.p ≤ m ∨ c'.p ≤ c.p ∧ b.w < 0x8000 := by
    by_cases q : 0 < sv y.v
    · rcases pos q with k | k
      · exact .inl (by omega)
      · exact .inl (by omega)
    rcases (neg (by omega)).2 with k | ⟨w, _, _, k⟩
    · exact .inl k
    by_cases zv : 0 < sv z.v
    · left
      rcases e with rfl | rfl
      · exact absurd zv q
      · obtain ⟨z1, z0⟩ := sv_pos zv
        exact ld.not_right low lo mb rfl (by rw [Round.right_stopped]; unfold rightOf dir; rw [ite_eq_right z0]; exact decide_eq_true z1)
    · exact .inr ⟨by omega, w⟩
  have grab (a : touch ≤ m) (p : b.p < 0xA800) (w : 0x8000 ≤ b.w) : False :=
    inv.no_grab_takes (.held k mv e k1 k4 pm near) (l.moved mv.moved).1 (by omega) ⟨⟨low, p⟩, w, by omega⟩
  have most : c'.p < 808896 := by
    rcases src with s | ⟨_, bk, s, _⟩
    · omega
    · have := bk.sv; omega
  refine ⟨fun c5 p5 => ?_, mb, by omega⟩
  -- behind pixel 3156 he has been stopped, unless he rises at `$A5` to `$A7`
  have key (no : ¬ (0x8000 ≤ b.w ∧ b.p < 0xA800)) : Back c'.x.v := by
    by_cases q : 0 < sv y.v
    · rcases pos q with ⟨e, _, k | k | k⟩ | ⟨_, v⟩
      · omega
      · omega
      · exact absurd k no
      · exact .inl v
    · exact (neg (by omega)).1
  have rising (w : 0x8000 ≤ b.w) (p : b.p < 0xB000) : c'.st ≠ 0 ∧ c'.air = b := by
    have k := ld.head low p w (by omega) (by omega)
    have r : risesOn (m / 256) true = true := by unfold risesOn; simp; omega
    rw [ite_eq_left r] at k
    exact ⟨(ld.rises low p w).1, k⟩
  cases (treads_height inv l mv low).1 with
  | floor p => exact .stands (ld.floor p).2.1 (key fun k => u16_absurd (u16_b0 k.2) p) most
  | rises p w a => exact .rises (by rw [(rising w p).2]; exact w) (key fun k => u16_absurd k.2 a) most
  | second p w a =>
    obtain ⟨st, e⟩ := rising w (u16_b0 p)
    refine .second st (by rw [e]; exact a) ?_
    have m8 : m < touch := Int.not_le.1 fun q => grab q p w
    rcases pl with k | ⟨_, k⟩
    · omega
    · exact (u16_absurd k w).elim
  | falls p w st cw cp e =>
    obtain ⟨_, ea⟩ := ld.sinks low p w
    have bk := key fun k => u16_absurd w k.1
    rcases src with s | ⟨_, bk0, s, q⟩
    · -- from beside the block
      have : ∃ n, quick (n + 1) c.air ∧ (n ≤ 2 ∨ n = 3 ∧ sv c.x.v ≤ 10) := by
        rcases u16_split c.air.p 0xA500 with k | k
        · exact br.enters s st cw k (by rw [← e]; exact low)
        · obtain ⟨n, qn, o⟩ := br.inside s st cw k cp
          obtain ⟨j, rfl, _⟩ := quick_next qn (by rw [← e]; exact p)
          exact ⟨j, qn, .inl (by omega)⟩
      obtain ⟨n, qn, o⟩ := this
      obtain ⟨j, hj, qj⟩ := quick_next qn (by rw [← e]; exact p)
      obtain rfl : j = n := by omega
      rw [← e, ← ea] at qj
      rcases o with o | ⟨rfl, o⟩
      · exact .falls (by rw [ea]; exact w) (by rw [ea]; exact p) bk j o qj (by omega)
      · omega
    · -- in the block already
      obtain ⟨n, few, qn, pl'⟩ := q cw cp
      obtain ⟨j, rfl, qj⟩ := quick_next qn (by rw [← e]; exact p)
      rw [← e, ← ea] at qj
      have := bk0.sv
      exact .falls (by rw [ea]; exact w) (by rw [ea]; exact p) bk j (by omega) qj (by omega)

/-- Behind any movement from there he is short of pixel 3162. -/
theorem Front.reach_takes {c : Foot} (h : Front c) (low : 0xA500 ≤ c.air.p) (ok : Round.Sane c.x) {y : X} {m : Int} {b : AirS} (tk : Round.Takes c y m b) : m < mast := by
  cases tk with
  | free mv => exact h.reach low ok mv
  | held k mv _ k1 _ p _ => have := h.reach low ok mv; omega

#print axioms Front.takes
end Smb.Level.Surface.FrontOf
