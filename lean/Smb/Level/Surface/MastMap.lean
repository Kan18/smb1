import Smb.Level.Surface.MastWalks

/-!
# From a level's map to `At P r`

`Planted P r`: the map around a flagpole in column `P`, as the loader draws it: rows 8 to 12 of the columns `P` − 2 to `P` + 2, and rows 0 to 9 of `P` − 2 to `P` + 1. The cells are those of `Map.place`, for the level's own columns.
`planted_base`, `planted_shaft`, `planted_straight`, `planted_whole`: what 1-1's lemmas ask of the moved state. `site_of`, `at_of`: `SiteAt P r` and `At P r` from the map, his pixel and his own cells.
-/
namespace Smb.Level.Surface.Mast
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Surface Smb.Level.Play
set_option maxRecDepth 12000

variable {q r : Ram} {i : UInt16} {P : Nat}

/-- The tile in row `q` of the pole's column and beside it (`c`: the column). -/
def mastTile (P c q : Nat) : UInt8 := if 11 ≤ q then 0x54 else if c = P then (if q = 10 then 0x61 else 0x25) else 0
/-- **The map around the pole.** -/
structure Planted (P : Nat) (r : Ram) : Prop where
  foot : ∀ c q, P ≤ c + 2 → c ≤ P + 2 → 8 ≤ q → q ≤ 12 → r (Map.place c q) = mastTile P c q
  over : ∀ c q, P ≤ c + 2 → c ≤ P + 1 → q ≤ 9 → if c = P then r (Map.place c q) = 0x24 ∨ r (Map.place c q) = 0x25 else r (Map.place c q) = 0

/-! ## The cells -/

/-- Row `q`, column 194 + `n` of 1-1, moved to `P`. -/
theorem back_place (two : 2 ≤ P) {n v : Nat} (h4 : 4 ≤ n) (h8 : n ≤ 8) (hv : v ≤ 12) (lt : 16 * P < 65536) : back (shift P) (0x500 + 16 * v + n).toUInt16 = Map.place (P + n - 6) v := by
  have e : (0x500 + 16 * v + n).toUInt16 = cellIn n.toUInt16 (16 * v).toUInt16 := by
    apply UInt16.toNat.inj
    unfold cellIn
    have a : n.toUInt16 &&& (0xF : UInt16) = n.toUInt16 := by
      rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl | rfl | rfl <;> decide
    have b : (n.toUInt16 < 16) = True := by
      rcases (by omega : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [a]; simp only [b, decide_true, Bool.cond_true, UInt16.add_zero]
    rw [UInt16.toNat_add, UInt16.toNat_add]
    show (0x500 + 16 * v + n) % 65536 = ((0x500 + n % 65536) % 65536 + 16 * v % 65536) % 65536
    omega
  have hc : n.toUInt16 < 32 := UInt16.lt_iff_toNat_lt.2 (by show n % 65536 < 32; omega)
  have hr : (16 * v).toUInt16 ≤ 0xC0 := UInt16.le_iff_toNat_le.2 (by show 16 * v % 65536 ≤ 192; omega)
  have h0 : (16 * v).toUInt16 &&& (0xF : UInt16) = 0 := by
    have : (16 * v).toUInt16 = 16 * v.toUInt16 := by apply UInt16.toNat.inj; simp [UInt16.toNat_mul]
    rw [this]; generalize v.toUInt16 = u; bv_decide
  obtain ⟨_, f2, f3, _⟩ := cell_facts _ _ hc hr h0
  rw [e]; unfold back; rw [f2, f3]
  -- the column, modulo 32
  have col : ((n.toUInt16 - (shift P >>> (4 : UInt16))) &&& (0x1F : UInt16)).toNat = (P + n - 6) % 32 := by
    have a : shift P = 0xC60 - 16 * P.toUInt16 := by
      unfold shift; congr 1; apply UInt16.toNat.inj; simp [UInt16.toNat_mul]
    have b : (n.toUInt16 - (shift P >>> (4 : UInt16))) &&& (0x1F : UInt16) = (P.toUInt16 + n.toUInt16 - 6) &&& (0x1F : UInt16) := by
      rw [a]; generalize P.toUInt16 = u, n.toUInt16 = w; bv_decide
    rw [b, UInt16.toNat_and]
    have c : (P.toUInt16 + n.toUInt16 - 6).toNat = P + n - 6 := by
      have s : (P.toUInt16 + n.toUInt16).toNat = P + n := by
        rw [UInt16.toNat_add]; show (P % 65536 + n % 65536) % 65536 = _; omega
      rw [UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.2 (by rw [s]; show 6 ≤ _; omega)), s]; rfl
    rw [c]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  generalize hg : (n.toUInt16 - (shift P >>> (4 : UInt16))) &&& (0x1F : UInt16) = g at col
  have gl : g < 32 := by rw [← hg]; generalize n.toUInt16 - (shift P >>> (4 : UInt16)) = u; bv_decide
  apply UInt16.toNat.inj
  unfold cellIn Map.place
  have g15 : (g &&& (0xF : UInt16)).toNat = g.toNat % 16 := by rw [UInt16.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  by_cases h : g < 16
  · have h' := UInt16.lt_iff_toNat_lt.1 h
    rw [col] at h'
    simp only [h, decide_true, Bool.cond_true, UInt16.add_zero]
    rw [UInt16.toNat_add, UInt16.toNat_add, g15, col, ite_eq_left (show (P + n - 6) % 32 < 16 from h')]
    show ((0x500 + (P + n - 6) % 32 % 16) % 65536 + 16 * v % 65536) % 65536 = (0x500 + 0 + 16 * v + (P + n - 6) % 16) % 65536
    omega
  · have h' : ¬ (P + n - 6) % 32 < 16 := fun k => h (UInt16.lt_iff_toNat_lt.2 (by rw [col]; exact k))
    simp only [h, decide_false, Bool.cond_false]
    rw [UInt16.toNat_add, UInt16.toNat_add, UInt16.toNat_add, g15, col, ite_eq_right h']
    show (((0x500 + (P + n - 6) % 32 % 16) % 65536 + 0xD0) % 65536 + 16 * v % 65536) % 65536 = (0x500 + 0xD0 + 16 * v + (P + n - 6) % 16) % 65536
    omega

theorem foot_cells : ((List.range 0x800).all fun a => !footing a.toUInt16 || (List.range 5).any fun k => (List.range 5).any fun v => a == 0x500 + 16 * (v + 8) + (k + 4)) = true := by native_decide
theorem shaft_cells : ((List.range 0x800).all fun a => !shaft a.toUInt16 || (List.range 4).any fun k => (List.range 10).any fun v => a == 0x500 + 16 * v + (k + 4)) = true := by native_decide
theorem foot_map : ((List.range 5).all fun k => (List.range 5).all fun v => poleMap (0x500 + 16 * (v + 8) + (k + 4)).toUInt16 == mastTile 6 (k + 4) (v + 8)) = true := by native_decide
theorem small_of {a : UInt16} (h : footing a = true ∨ shaft a = true) : a.toNat < 0x800 := by
  have : a < 0x800 := by revert h; unfold footing shaft; bv_decide
  exact UInt16.lt_iff_toNat_lt.1 this

theorem foot_cell {a : UInt16} (h : footing a = true) : ∃ n v, 4 ≤ n ∧ n ≤ 8 ∧ 8 ≤ v ∧ v ≤ 12 ∧ a = (0x500 + 16 * v + n).toUInt16 ∧ poleMap a = mastTile 6 n v := by
  have t := List.all_eq_true.1 foot_cells a.toNat (List.mem_range.2 (small_of (.inl h)))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h] at t
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, beq_iff_eq] at t
  obtain ⟨k, hk, v, hv, e⟩ := t
  have m := List.all_eq_true.1 (List.all_eq_true.1 foot_map k (List.mem_range.2 hk)) v (List.mem_range.2 hv)
  have e' : a = (0x500 + 16 * (v + 8) + (k + 4)).toUInt16 := by rw [← e]; exact UInt16.ofNat_toNat.symm
  exact ⟨k + 4, v + 8, by omega, by omega, by omega, by omega, e', by rw [e']; exact eq_of_beq m⟩
theorem shaft_cell {a : UInt16} (h : shaft a = true) : ∃ n v, 4 ≤ n ∧ n ≤ 7 ∧ v ≤ 9 ∧ a = (0x500 + 16 * v + n).toUInt16 := by
  have t := List.all_eq_true.1 shaft_cells a.toNat (List.mem_range.2 (small_of (.inr h)))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat, h] at t
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, beq_iff_eq] at t
  obtain ⟨k, hk, v, hv, e⟩ := t
  exact ⟨k + 4, v, by omega, by omega, by omega, by rw [← e]; exact UInt16.ofNat_toNat.symm⟩
theorem digit {n v : Nat} (h4 : 4 ≤ n) (h8 : n ≤ 8) (_ : v ≤ 12) : ((0x500 + 16 * v + n).toUInt16 &&& (0xF : UInt16) = 6) ↔ n = 6 := by
  have e : ((0x500 + 16 * v + n).toUInt16 &&& (0xF : UInt16)).toNat = n := by
    rw [UInt16.toNat_and]
    show (0x500 + 16 * v + n) % 65536 &&& (2 ^ 4 - 1) = n
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  exact ⟨fun h => by rw [h] at e; exact e.symm, fun h => UInt16.toNat.inj (by rw [e, h]; rfl)⟩

/-! ## The map of the moved state -/

theorem buffer_of {a : UInt16} (h : footing a = true ∨ shaft a = true) : inside a = true := by revert h; unfold inside footing shaft; bv_decide

theorem planted_base (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) : Base (moved P r) := fun a ha => by
  obtain ⟨n, v, n4, n8, v8, v12, e, m⟩ := foot_cell ha
  unfold moved
  rw [slide_in (buffer_of (.inl ha)), m, e, back_place two n4 n8 v12 lt, h.foot (P + n - 6) v (by omega) (by omega) v8 v12]
  unfold mastTile
  by_cases c : n = 6
  · rw [ite_eq_left (show P + n - 6 = P by omega), ite_eq_left c]
  · rw [ite_eq_right (show ¬ P + n - 6 = P by omega), ite_eq_right c]
theorem over_at (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) {a : UInt16} (ha : shaft a = true) :
    if a &&& 0xF = 6 then moved P r a = 0x24 ∨ moved P r a = 0x25 else moved P r a = 0 := by
  obtain ⟨n, v, n4, n7, v9, e⟩ := shaft_cell ha
  have o := h.over (P + n - 6) v (by omega) (by omega) v9
  have m : moved P r a = r (Map.place (P + n - 6) v) := by
    unfold moved; rw [slide_in (buffer_of (.inr ha)), e, back_place two n4 (by omega) (by omega) lt]
  rw [m]
  have d := digit (n := n) (v := v) n4 (by omega) (by omega)
  rw [← e] at d
  by_cases c : n = 6
  · rw [ite_eq_left (d.2 c)]; rwa [ite_eq_left (show P + n - 6 = P by omega)] at o
  · rw [ite_eq_right fun k => c (d.1 k)]; rwa [ite_eq_right (show ¬ P + n - 6 = P by omega)] at o
theorem planted_shaft (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) : Shaft (moved P r) := fun a ha => by
  have o := over_at two lt h ha
  split at o
  · exact .inr o
  · exact .inl o
theorem planted_straight (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) : Straight (moved P r) := fun a ha n => by
  have o := over_at two lt h ha
  rwa [ite_eq_right n] at o
theorem planted_whole (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) : Steer.Whole (moved P r) := fun a ha n => by
  have o := over_at two lt h ha
  rw [ite_eq_left n] at o
  rcases o with o | o <;> rw [o] <;> decide

/-! ## He is by the pole -/

theorem moved_px (lt : 16 * P < 65536) (l1 : 16 * P ≤ Push.px r + 3168) (l2 : Push.px r + 3168 < 16 * P + 65536) : Push.px (moved P r) = Push.px r + 3168 - 16 * P := by
  have t := place_eq lt l1 l2
  have e : moved P r 0x400 = r 0x400 := moved_stays (by decide)
  unfold placeAt placeR at t; rw [e] at t
  unfold Push.px at *; omega

/-- His own cells, as `Site` has them. -/
structure Playing (r : Ram) : Prop where
  spring : r 0x70E = 0
  size : r 0x754 ≤ 1
  crouch : r 0x714 = 0 ∨ r 0x754 = 0
  dry : r 0x704 = 0
  screen : r 0xB5 = 1
  live : r 0x716 = 0
  engine : r 0x0E = 8

theorem page_moved (lt : 16 * P < 65536) (a : 16 * P ≤ Push.px r + 32) (b : Push.px r < 16 * P + 32) : moved P r 0x6D = 0x0C ∧ (moved P r 0x86).toNat = Push.px r + 96 - 16 * P := by
  have f := moved_px (r := r) lt (by omega) (by omega)
  have x := (moved P r 0x86).toNat_lt
  have y := (moved P r 0x6D).toNat_lt
  unfold Push.px at f a b ⊢
  exact ⟨UInt8.toNat.inj (by show _ = 12; omega), by omega⟩

/-- **By the pole, at any height**, from two columns before it to its right side. -/
theorem site_of (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) (u : Playing r) (a : 16 * P ≤ Push.px r + 32) (b : Push.px r < 16 * P + 19) : SiteAt P r := by
  obtain ⟨p, x⟩ := page_moved lt a (by omega)
  exact ⟨planted_base two lt h, planted_shaft two lt h, p, UInt8.le_iff_toNat_le.2 (by rw [x]; show 64 ≤ _; omega), UInt8.lt_iff_toNat_lt.2 (by rw [x]; show _ < 115; omega),
    (moved_stays (by decide)).trans u.spring, by rw [moved_stays (i := 0x754) (by decide)]; exact u.size,
    by rw [moved_stays (i := 0x714) (by decide), moved_stays (i := 0x754) (by decide)]; exact u.crouch, (moved_stays (by decide)).trans u.dry, (moved_stays (by decide)).trans u.screen,
    (moved_stays (by decide)).trans u.live, (moved_stays (by decide)).trans u.engine⟩
/-- **A level's map gives `At P r`**: he is not yet as low as the block's top, or he falls onto it slowly enough (`Soft4`). -/
theorem at_of (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) (u : Playing r) (a : 16 * P ≤ Push.px r + 32) (b : Push.px r < 16 * P + 19) (d : Steer.Soft4 r) : At P r :=
  (near_soft_at (site_of two lt h u a b) d).imp id fun k => ⟨k, planted_straight two lt h⟩
/-- By the pole's foot also behind it. -/
theorem foot_of (two : 2 ≤ P) (lt : 16 * P < 65536) (h : Planted P r) (u : Playing r) (a : 16 * P ≤ Push.px r + 32) (b : Push.px r < 16 * P + 32) (y : 0xA0 ≤ r 0xCE) (d : Steer.Soft4 r) : At P r := by
  obtain ⟨p, x⟩ := page_moved lt a b
  obtain ⟨d1, d2⟩ := soft_at (P := P) d
  have k : Ready (moved P r) := ⟨planted_base two lt h, p, UInt8.le_iff_toNat_le.2 (by rw [x]; show 64 ≤ _; omega), UInt8.lt_iff_toNat_lt.2 (by rw [x]; show _ < 128; omega),
    by rw [moved_stays (i := 0xCE) (by decide)]; exact y, d1, d2,
    (moved_stays (by decide)).trans u.spring, by rw [moved_stays (i := 0x754) (by decide)]; exact u.size,
    by rw [moved_stays (i := 0x714) (by decide), moved_stays (i := 0x754) (by decide)]; exact u.crouch, (moved_stays (by decide)).trans u.dry, (moved_stays (by decide)).trans u.screen,
    (moved_stays (by decide)).trans u.live, (moved_stays (by decide)).trans u.engine⟩
  exact .inl k

/-! ## 1-1 -/

theorem one_cells : ((List.range 5).all fun k => (List.range 5).all fun v => footing (Map.place (196 + k) (v + 8)) && poleMap (Map.place (196 + k) (v + 8)) == mastTile 198 (196 + k) (v + 8)) = true ∧
    ((List.range 4).all fun k => (List.range 10).all fun v => shaft (Map.place (196 + k) v) && (Map.place (196 + k) v &&& 0xF == 6) == (k == 2)) = true := by native_decide
/-- 1-1's facts about its pole are `Planted 198`. -/
theorem planted_one (b : Base r) (s : Shaft r) (z : Straight r) (f : Steer.Whole r) : Planted 198 r where
  foot c q c1 c2 q1 q2 := by
    obtain ⟨k, rfl⟩ : ∃ k, c = 196 + k := ⟨c - 196, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, q = v + 8 := ⟨q - 8, by omega⟩
    have t := List.all_eq_true.1 (List.all_eq_true.1 one_cells.1 k (List.mem_range.2 (by omega))) v (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true] at t
    rw [b _ t.1]; exact eq_of_beq t.2
  over c q c1 c2 q1 := by
    obtain ⟨k, rfl⟩ : ∃ k, c = 196 + k := ⟨c - 196, by omega⟩
    have t := List.all_eq_true.1 (List.all_eq_true.1 one_cells.2 k (List.mem_range.2 (by omega))) q (List.mem_range.2 (by omega))
    rw [Bool.and_eq_true] at t
    have e := eq_of_beq t.2
    by_cases h : k = 2
    · have n : Map.place (196 + k) q &&& 0xF = 6 := eq_of_beq (e.trans (beq_iff_eq.2 h))
      rw [ite_eq_left (show 196 + k = 198 by omega)]
      exact (s _ t.1).resolve_left (f _ t.1 n)
    · have n : ¬ Map.place (196 + k) q &&& 0xF = 6 := fun n => h (eq_of_beq (e.symm.trans (beq_iff_eq.2 n)))
      rw [ite_eq_right (show ¬ 196 + k = 198 by omega)]
      exact z _ t.1 n

#print axioms at_of
#print axioms foot_of
#print axioms planted_one
end Smb.Level.Surface.Mast
