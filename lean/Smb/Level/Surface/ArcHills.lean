import Smb.Level.Surface.ArcHillA
import Smb.Level.Surface.ArcHillB
import Smb.Level.Surface.ArcHillC
import Smb.Level.Surface.ArcHillD
import Smb.Level.Surface.UnitTrailTime

/-!
# Where there is nothing to land on: the run

`Hills r`: the map premise, for the columns near him. `Bald q`: the places where the tables of `ArcCells` hold. `hill_run`: from `$B15A` to `$B15D`, `$1D` is 1 or 2 behind the collision, and his height, his speeds upwards and
his gravities are as they were. A Mario of any size.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (stackC)
set_option maxRecDepth 12000

/-- **What is asked of the block buffer** between the pipe and the pole, in the columns at most `K`/256 pixels from him: columns 179 to 196 are empty in the rows 0 to 2, columns 190 to 196 in the
rows 0 to 7. Column 189 is the last of the stairs: nothing, or its tile. Columns further off need not be drawn yet, or may have been drawn over. -/
structure HillsBy (K : Int) (r : Ram) : Prop where
  over : ∀ q < 3, ∀ c : Nat, 179 ≤ c → c ≤ 196 → placeR r ≤ 4096 * c + K → 4096 * c ≤ placeR r + K → r (cell q c) = 0
  behind : ∀ q < 8, ∀ c : Nat, 190 ≤ c → c ≤ 196 → placeR r ≤ 4096 * c + K → 4096 * c ≤ placeR r + K → r (cell q c) = 0
  last : ∀ q < 8, placeR r ≤ 774144 + K → 774144 ≤ placeR r + K → r (cell q 189) = 0 ∨ r (cell q 189) = 0x61

/-- Between two frames: 80 pixels, 5 columns. -/
abbrev Hills : Ram → Prop := HillsBy 20480

/-- He is high up over the stairs, or behind them and above row 8. -/
def Bald (q : Ram) : Prop := placeR q < 802816 ∧ ((q 0xCE < 0x30 ∧ 733952 ≤ placeR q) ∨ (0x30 ≤ q 0xCE ∧ q 0xCE < 0x80 ∧ 777472 ≤ placeR q))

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

theorem HillsBy.has {r : Ram} (h : HillsBy 19712 r) {z : Zone} (g : good z = true) (sl : slim z = true) (at_ : Has z.place r) : Has z.map r := fun d hd => by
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

/-- He is ready for the tables. -/
structure Calls (q : Ram) : Prop where
  eight : q 0x0E = 8
  one : q 0xB5 = 1
  state : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2
  dry : q 0x704 = 0

theorem hill_pre {q : Ram} (m : late.Mem q) (h : HillsBy 19712 q) (k : Calls q) {z : Zone} (g : good z = true ∧ slim z = true) (p : Has z.place q) {y : VS} (hy : y.mem (q 0xCE) = true) :
    Has (hillPre z y) q := by
  have g4 : (VS.set [0, 4]).mem (q 0x714) = true := VS.sub_sound (by native_decide : (gAt late.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (q 0x754) = true := VS.sub_sound (by native_decide : (gAt late.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  refine Has.sort (Has.app (Has.app p (h.has g.1 g.2 p)) fun d hd => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [VS.mem, k.eight]
  · simp [VS.mem, k.one]
  · simpa [VS.mem] using k.state
  · exact hy
  · simp [VS.mem, k.dry]
  · exact g1
  · exact g4

private theorem stack_out : ∀ d ∈ (0x0E, VS.set [4, 8]) :: (0xB5, VS.set [1]) :: stackC, d.1 < 0x800 ∧ inRanges hillW d.1 = false := by decide
private theorem thin_hill (a : UInt16) (h : inRanges hillW a = false) : inRanges thinW a = false := by
  simp only [inRanges, hillW, thinW, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

section
attribute [local irreducible] late hillPre

/-- **The collision where there is nothing to land on**, from `$B15A` to `$B15D`: he is in the air, and all is as it was but for the cells `hillW`. -/
theorem hill_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (H : HillsBy 19712 c.p.ram) (K : Calls c.p.ram) (B : Bald c.p.ram) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ (c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      ∀ a, a < 0x800 → inRanges hillW a = false → c'.p.ram a = c.p.ram a := by
  have w : Has Steer.backC c.p.ram := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, K.eight]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, K.one]
    · exact k d hd
  have go {z : Zone} {ys : List VS} {W : List (UInt16 × UInt16)} {o : Cells} (ok : late.casesOk (hillR z) 0xB15A 0xB15D 0xF7 W (ys.map fun y => (hillPre z y, o)) = true)
      (g : good z = true ∧ slim z = true) (p : Has z.place c.p.ram) {y : VS} (hy : y ∈ ys) (my : y.mem (c.p.ram 0xCE) = true) (ho : (0x1D, .set [1, 2]) ∈ o)
      (hW : ∀ a, inRanges hillW a = false → inRanges W a = false) :
      Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ (c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
        ∀ a, a < 0x800 → inRanges hillW a = false → c'.p.ram a = c.p.ram a := by
    refine ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags (hill_pre h.mem H K g p my) h.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨a, post⟩
    have sm : ∀ a, a < 0x800 → inRanges hillW a = false → c'.p.ram a = c.p.ram a := fun i i8 hi => a.same i i8 (hW i hi)
    exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, w.same fun d hd => sm _ (stack_out d hd).1 (stack_out d hd).2, by simpa [VS.mem] using post _ ho, sm⟩
  obtain ⟨hi, ⟨y, lo⟩ | ⟨y0, y1, lo⟩⟩ := B
  · obtain ⟨z, hz, p⟩ := zone_a lo hi
    obtain ⟨v, hv, mv⟩ := band_a (c.p.ram 0xCE).toNat (UInt8.lt_iff_toNat_lt.1 y)
    rw [show (c.p.ram 0xCE).toNat.toUInt8 = c.p.ram 0xCE from UInt8.ofNat_toNat] at mv
    have ok : hillOk z heightsA = true := by
      rcases List.mem_append.1 hz with hz | hz
      · exact List.all_eq_true.1 flat_a z hz
      · exact List.all_eq_true.1 edge_a z hz
    exact go ok ⟨good_a z hz, slim_a z hz⟩ p hv mv (List.mem_singleton.2 rfl) thin_hill
  · have n0 := UInt8.le_iff_toNat_le.1 y0
    have n1 := UInt8.lt_iff_toNat_lt.1 y1
    simp only [show (0x30 : UInt8).toNat = 48 from rfl, show (0x80 : UInt8).toNat = 128 from rfl] at n0 n1
    have i8 : ((c.p.ram 0xCE).toNat - 48) / 16 < 5 := by omega
    have mv : (heightB (((c.p.ram 0xCE).toNat - 48) / 16)).mem (c.p.ram 0xCE) = true := span_mem (by omega) (by omega)
    generalize ((c.p.ram 0xCE).toNat - 48) / 16 = i at i8 mv
    have hi8 := List.mem_range.2 i8
    by_cases wall : placeR c.p.ram < 777728
    · have p : Has (wallB i).place c.p.ram := at_place (g := 11) (x := 0xDD) (n := 1) (N := (placeR c.p.ram).toNat) (by decide) (by omega) (by omega) (by omega) (by decide)
      exact go (List.all_eq_true.1 wall_b i hi8) ⟨good_b i i8 _ (by simp), slim_b i i8 _ (by simp)⟩ p (List.mem_singleton.2 rfl) mv (by simp) fun _ e => e
    · rcases zone_b i (q := c.p.ram) (by omega) hi with ⟨z, hz, p⟩ | ⟨z, hz, p⟩
      · exact go (List.all_eq_true.1 (List.all_eq_true.1 flat_b i hi8) z hz) ⟨good_b i i8 z (by simp [hz]), slim_b i i8 z (by simp [hz])⟩ p (List.mem_singleton.2 rfl) mv (List.mem_singleton.2 rfl) thin_hill
      · exact go (List.all_eq_true.1 (List.all_eq_true.1 edge_b i hi8) z hz) ⟨good_b i i8 z (by simp [hz]), slim_b i i8 z (by simp [hz])⟩ p (List.mem_singleton.2 rfl) mv (List.mem_singleton.2 rfl) thin_hill
end

#print axioms hill_run
end Smb.Level.Surface.Arcs
