import Smb.Level.Surface.PerchHillA
import Smb.Level.Surface.PerchHillB
import Smb.Level.Surface.PerchHillC
import Smb.Level.Surface.ArcHills
import Smb.Level.Play.TouchTail

/-!
# Where there is nothing to land on, for a hurt Mario

`bald_run`: `Arcs.hill_run` for `$0E` = `$A`, in the area `passing`. `sky_run`: above the screen. The zones are those of `ArcHills`, whose lemmas about them are private there.
-/
namespace Smb.Level.Surface.Perched
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Arcs (Zone cell HillsBy Bald thinW hillW hillR heightsA heightB rowsA rowsB flatA edgeA wallB flatB edgeB)
open Smb.Level.Play.Shrink (hurtC homeC doneC pose Poised Touches)
set_option maxRecDepth 12000

/-! ## The zones -/

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (Steer.span a n).mem u = true := by
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

private theorem band_a : ∀ n < 0x30, ∃ y ∈ heightsA, y.mem n.toUInt8 = true := by native_decide

private def good (z : Zone) : Bool := z.rows.all fun q => decide (q < 8) && z.columns.all fun c => decide (179 ≤ c ∧ c ≤ 196) && (decide (q < 3) || decide (189 ≤ c))

private theorem good_a : ∀ z ∈ flatA ++ edgeA, good z = true := by native_decide
private theorem good_b : ∀ i < 5, ∀ z ∈ wallB i :: flatB i ++ edgeB i, good z = true := by native_decide

/-- A zone has 64 pixels at most. -/
private def slim (z : Zone) : Bool := decide (z.g < 256 ∧ z.x + z.n ≤ 256 ∧ z.n ≤ 64)
private theorem slim_a : ∀ z ∈ flatA ++ edgeA, slim z = true := by native_decide
private theorem slim_b : ∀ i < 5, ∀ z ∈ wallB i :: flatB i ++ edgeB i, slim z = true := by native_decide

private theorem place_in {q : Ram} {z : Zone} (g : slim z = true) (h : Has z.place q) :
    65536 * (z.g : Int) + 256 * z.x ≤ placeR q ∧ placeR q < 65536 * (z.g : Int) + 256 * (z.x + z.n) := by
  have g := of_decide_eq_true g
  have h1 : q 0x6D = z.g.toUInt8 := by simpa [VS.mem] using h (0x6D, .set [z.g.toUInt8]) (by simp [Zone.place])
  have h2 : (Steer.span z.x z.n).mem (q 0x86) = true := h (0x86, Steer.span z.x z.n) (by simp [Zone.place])
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at h2
  obtain ⟨k, hk, h2⟩ := h2
  have n1 : (q 0x6D).toNat = z.g := by rw [h1, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have n2 : (q 0x86).toNat = z.x + k := by rw [← h2, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have := (q 0x400).toNat_lt
  unfold placeR; rw [n1, n2]
  omega

private theorem hills_has {r : Ram} (h : HillsBy 19712 r) {z : Zone} (g : good z = true) (sl : slim z = true) (at_ : Has z.place r) : Has z.map r := fun d hd => by
  obtain ⟨p1, p2⟩ := place_in sl at_
  have sl := of_decide_eq_true sl
  obtain ⟨q, hq, hd⟩ := List.mem_flatMap.1 hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  have hw := of_decide_eq_true (List.mem_filter.1 hc).2
  have n1 : placeR r ≤ 4096 * (c : Int) + 19712 := by omega
  have n2 : 4096 * (c : Int) ≤ placeR r + 19712 := by omega
  have k := List.all_eq_true.1 g q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at k
  obtain ⟨q11, k⟩ := k
  obtain ⟨⟨c1, c2⟩, k⟩ := k c hc
  show (VS.set (if c = 189 ∧ 3 ≤ q then [0, 0x61] else [0])).mem (r (cell q c)) = true
  split
  · next e => rw [e.1] at n1 n2 ⊢; rcases h.last q q11 (by omega) (by omega) with k | k <;> rw [k] <;> decide
  · next e =>
    have : r (cell q c) = 0 := by
      by_cases q3 : q < 3
      · exact h.over q q3 c c1 c2 n1 n2
      · exact h.behind q q11 c (by omega) c2 n1 n2
    rw [this]; decide

private theorem at_place {q : Ram} {g x n : Nat} (hg : g < 256) {N : Nat} (hN : placeR q = N) (h1 : 65536 * g + 256 * x ≤ N) (h2 : N < 65536 * g + 256 * (x + n)) (hx : x + n ≤ 256) :
    Has [(0x6D, .set [g.toUInt8]), (0x86, Steer.span x n)] q := by
  have f4 := (q 0x400).toNat_lt
  have f8 := (q 0x86).toNat_lt
  unfold placeR at hN
  have pn : (q 0x6D).toNat = g := by omega
  have pg : q 0x6D = g.toUInt8 := by rw [← pn]; exact UInt8.ofNat_toNat.symm
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · simp [VS.mem, pg]
  · show (Steer.span x n).mem (q 0x86) = true
    exact span_mem (by omega) (by omega)

/-- The zone he is in. -/
private theorem zone_a {q : Ram} (lo : 733952 ≤ placeR q) (hi : placeR q < 802816) : ∃ z ∈ flatA ++ edgeA, Has z.place q := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ placeR q by omega)
  rw [hN] at lo hi
  by_cases k1 : N < 65536 * 11 + 256 * (0x33 + 0x2D)
  · exact ⟨⟨11, 0x33, 0x2D, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) k1 (by dsimp only; omega)⟩
  by_cases k2 : N < 65536 * 11 + 256 * (0x60 + 0x30)
  · exact ⟨⟨11, 0x60, 0x30, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) k2 (by dsimp only; omega)⟩
  by_cases k3 : N < 65536 * 11 + 256 * (0x90 + 0x30)
  · exact ⟨⟨11, 0x90, 0x30, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) k3 (by dsimp only; omega)⟩
  by_cases k4 : N < 65536 * 11 + 256 * (0xC0 + 0x20)
  · exact ⟨⟨11, 0xC0, 0x20, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) k4 (by dsimp only; omega)⟩
  by_cases k5 : N < 65536 * 11 + 256 * (0xE0 + 0x13)
  · exact ⟨⟨11, 0xE0, 0x13, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) k5 (by dsimp only; omega)⟩
  by_cases k6 : N < 786432
  · refine ⟨⟨11, 0xF3 + (N / 256 - 0xBF3), 1, rowsA⟩, List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩), ?_⟩
    exact at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact ⟨⟨12, 0, 0x40, rowsA⟩, by simp [flatA], at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)⟩

private theorem zone_b (i : Nat) {q : Ram} (lo : 777728 ≤ placeR q) (hi : placeR q < 802816) : (∃ z ∈ flatB i, Has z.place q) ∨ ∃ z ∈ edgeB i, Has z.place q := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ placeR q by omega)
  rw [hN] at lo hi
  by_cases k4 : N < 65536 * 11 + 256 * (0xDE + 2)
  · exact .inl ⟨⟨11, 0xDE, 2, rowsB i⟩, by simp [flatB], at_place (by dsimp only; omega) hN (by dsimp only; omega) k4 (by dsimp only; omega)⟩
  by_cases k5 : N < 65536 * 11 + 256 * (0xE0 + 0x13)
  · exact .inl ⟨⟨11, 0xE0, 0x13, rowsB i⟩, by simp [flatB], at_place (by dsimp only; omega) hN (by dsimp only; omega) k5 (by dsimp only; omega)⟩
  by_cases k6 : N < 786432
  · refine .inr ⟨⟨11, 0xF3 + (N / 256 - 0xBF3), 1, rowsB i⟩, List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    exact at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact .inl ⟨⟨12, 0, 0x40, rowsB i⟩, by simp [flatB], at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)⟩

/-! ## The runs -/

/-- He is in the air behind it, as he was in front; above `$CE` = `$30` no wall pushes him either. -/
def Floats (q x : Ram) : Prop :=
  (x 0x1D = 1 ∨ x 0x1D = 2) ∧ (∀ i ∈ ([0xCE, 0x9F, 0x433] : List UInt16), x i = q i) ∧ (q 0xB5 = 0 ∨ q 0xCE < 0x30 → x 0x6D = q 0x6D ∧ x 0x86 = q 0x86)

private theorem carried : ∀ i ∈ ([0x0E, 0x747, 0x70B, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC, 0x340, 0x773, 0x746, 0x7F8, 0xCE, 0x9F, 0x433] : List UInt16) ++ saved, i < 0x800 ∧ inRanges hillW i = false := by decide
private theorem thin_hill (a : UInt16) (h : inRanges hillW a = false) : inRanges thinW a = false := by
  simp only [inRanges, hillW, thinW, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem floats {W : List (UInt16 × UInt16)} {c d : Plan.Core} (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (hW : ∀ a, inRanges hillW a = false → inRanges W a = false)
    (a : passing.Across 0xB15D 0xF7 W c.p.ram d) (s : d.p.ram 0x1D = 1 ∨ d.p.ram 0x1D = 2)
    (w : c.p.ram 0xB5 = 0 ∨ c.p.ram 0xCE < 0x30 → inRanges W 0x6D = false ∧ inRanges W 0x86 = false) : Touches Floats c d := by
  have e : ∀ i ∈ ([0x0E, 0x747, 0x70B, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC, 0x340, 0x773, 0x746, 0x7F8, 0xCE, 0x9F, 0x433] : List UInt16) ++ saved, d.p.ram i = c.p.ram i :=
    fun i hi => a.same i (carried i hi).1 (hW i (carried i hi).2)
  refine ⟨⟨a.here, a.flags, a.mem, fun x hx => ?_⟩, fun i hi => e i (List.mem_append_right _ hi), fun i hi => e i (by revert i; decide), s, fun i hi => e i (by revert i; decide), fun k => ⟨a.same _ (by decide) (w k).1, a.same _ (by decide) (w k).2⟩⟩
  have k {y : UInt16 × VS} (hy : y ∈ (hurtC [0, 1] ++ homeC) ++ Shrink.bodyC) (z : y.1 ∈ ([0x0E, 0x747, 0x70B, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC, 0x340, 0x773, 0x746, 0x7F8, 0xCE, 0x9F, 0x433] : List UInt16) ++ saved) :
      y.2.mem (d.p.ram y.1) = true := by rw [e y.1 z]; exact h.cells y hy
  simp only [doneC, homeC, Shrink.bodyC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := k (y := (0x0E, .set [0xA])) (by simp [hurtC]) (by simp)
    have : d.p.ram 0x0E = 0xA := by simpa [VS.mem] using this
    simp [VS.mem, this]
  all_goals exact k (by simp [hurtC, homeC, Shrink.bodyC]) (by simp)

/-- **Above the screen** the collision does nothing. -/
theorem sky_run {c : Plan.Core} (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (zero : c.p.ram 0xB5 = 0) :
    Thru passing.spec [] c (Touches Floats c) := by
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using h.cells (0x0E, .set [0xA]) (by simp [hurtC])
  refine ((Area.casesAt sky_ok (List.mem_singleton.2 rfl) h.here h.flags (fun d hd => ?_) h.mem).mono_avoid fun _ ha => absurd ha List.not_mem_nil).mono fun d ⟨a, p⟩ =>
    floats h thin_hill a (by simpa [VS.mem] using p _ (List.mem_singleton.2 rfl)) fun _ => by decide
  simp only [skyIn, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · simp [VS.mem, eA]
  · simp [VS.mem, zero]
  · simpa [VS.mem] using st

private theorem hill_pre {q : Ram} (m : passing.Mem q) (h : HillsBy 19712 q) (eA : q 0x0E = 0xA) (one : q 0xB5 = 1) (st : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) {z : Zone} (g : good z = true ∧ slim z = true)
    (p : Has z.place q) {y : VS} (hy : y.mem (q 0xCE) = true) : Has (hillPre z y) q := by
  have g4 : (VS.set [0, 4]).mem (q 0x714) = true := VS.sub_sound (by native_decide : (gAt passing.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (q 0x754) = true := VS.sub_sound (by native_decide : (gAt passing.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  have g0 : (VS.set [0]).mem (q 0x704) = true := VS.sub_sound (by native_decide : (gAt passing.G 0x704).sub (.set [0]) = true) (m.glob 0x704)
  refine Has.sort (Has.app (Has.app p (hills_has h g.1 g.2 p)) fun d hd => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [VS.mem, eA]
  · simp [VS.mem, one]
  · simpa [VS.mem] using st
  · exact hy
  · exact g0
  · exact g1
  · exact g4

section
attribute [local irreducible] passing hillPre

/-- **Over the stairs and behind them** he does not land, and nothing stops him. -/
theorem bald_run {c : Plan.Core} (h : Shrink.Mid 0xB15A 0xF7 (hurtC [0, 1] ++ homeC) c) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (one : c.p.ram 0xB5 = 1)
    (B : Bald c.p.ram) (H : HillsBy 19712 c.p.ram) : Thru passing.spec [] c (Touches Floats c) := by
  have eA : c.p.ram 0x0E = 0xA := by simpa [VS.mem] using h.cells (0x0E, .set [0xA]) (by simp [hurtC])
  have go {z : Zone} {ys : List VS} {W : List (UInt16 × UInt16)} {o : Cells} (ok : passing.casesOk (hillR z) 0xB15A 0xB15D 0xF7 W (ys.map fun y => (hillPre z y, o)) = true)
      (g : good z = true ∧ slim z = true) (p : Has z.place c.p.ram) {y : VS} (hy : y ∈ ys) (my : y.mem (c.p.ram 0xCE) = true) (ho : (0x1D, .set [1, 2]) ∈ o)
      (hW : ∀ a, inRanges hillW a = false → inRanges W a = false)
      (w : c.p.ram 0xB5 = 0 ∨ c.p.ram 0xCE < 0x30 → inRanges W 0x6D = false ∧ inRanges W 0x86 = false) : Thru passing.spec [] c (Touches Floats c) :=
    ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags (hill_pre h.mem H eA one st g p my) h.mem).mono_avoid fun _ ha => absurd ha List.not_mem_nil).mono fun _ ⟨a, post⟩ =>
      floats h hW a (by simpa [VS.mem] using post _ ho) w
  obtain ⟨hi, ⟨y, lo⟩ | ⟨y0, y1, lo⟩⟩ := B
  · obtain ⟨z, hz, p⟩ := zone_a lo hi
    obtain ⟨v, hv, mv⟩ := band_a (c.p.ram 0xCE).toNat (UInt8.lt_iff_toNat_lt.1 y)
    rw [show (c.p.ram 0xCE).toNat.toUInt8 = c.p.ram 0xCE from UInt8.ofNat_toNat] at mv
    have ok : hillOk z heightsA = true := by
      rcases List.mem_append.1 hz with hz | hz
      · exact List.all_eq_true.1 flat_a z hz
      · exact List.all_eq_true.1 edge_a z hz
    exact go ok ⟨good_a z hz, slim_a z hz⟩ p hv mv (List.mem_singleton.2 rfl) thin_hill fun _ => by decide
  · have n0 := UInt8.le_iff_toNat_le.1 y0
    have n1 := UInt8.lt_iff_toNat_lt.1 y1
    simp only [show (0x30 : UInt8).toNat = 48 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at n0 n1
    have i8 : ((c.p.ram 0xCE).toNat - 48) / 16 < 5 := by omega
    have mv : (heightB (((c.p.ram 0xCE).toNat - 48) / 16)).mem (c.p.ram 0xCE) = true := span_mem (by omega) (by omega)
    generalize ((c.p.ram 0xCE).toNat - 48) / 16 = i at i8 mv
    have hi8 := List.mem_range.2 i8
    by_cases wall : placeR c.p.ram < 777728
    · have p : Has (wallB i).place c.p.ram := at_place (g := 11) (x := 0xDD) (n := 1) (N := (placeR c.p.ram).toNat) (by decide) (by omega) (by omega) (by omega) (by decide)
      exact go (List.all_eq_true.1 wall_b i hi8) ⟨good_b i i8 _ (by simp), slim_b i i8 _ (by simp)⟩ p (List.mem_singleton.2 rfl) mv (by simp) (fun _ e => e) fun k => (k.elim (fun k => by rw [one] at k; exact absurd k (by decide)) fun k => (u8_absurd k y0).elim)
    · rcases zone_b i (q := c.p.ram) (by omega) hi with ⟨z, hz, p⟩ | ⟨z, hz, p⟩
      · exact go (List.all_eq_true.1 (List.all_eq_true.1 flat_b i hi8) z hz) ⟨good_b i i8 z (by simp [hz]), slim_b i i8 z (by simp [hz])⟩ p (List.mem_singleton.2 rfl) mv (List.mem_singleton.2 rfl) thin_hill fun _ => by decide
      · exact go (List.all_eq_true.1 (List.all_eq_true.1 edge_b i hi8) z hz) ⟨good_b i i8 z (by simp [hz]), slim_b i i8 z (by simp [hz])⟩ p (List.mem_singleton.2 rfl) mv (List.mem_singleton.2 rfl) thin_hill fun _ => by decide
end

#print axioms sky_run
#print axioms bald_run
end Smb.Level.Surface.Perched
