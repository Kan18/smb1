import Smb.Level.Surface.LagOpenA
import Smb.Level.Surface.LagOpenB
import Smb.Level.Surface.LagOpenC
import Smb.Level.Surface.ArcHills
import Smb.Level.Surface.OpenAir
import Smb.Level.Surface.SoleRun

/-!
# Between the stairs and the pole's columns no wall pushes him

`open_still`: at the pixels 3040 to 3135, at any height down to 4 pixels in the floor, the collision (`$B15A` to `$B15D`) writes only the cells `floorW`: his place and his speed cells stay as they were. The map: `HillsBy` (rows 0 to 7), `Vacant` (rows 7 to
10), `Soled` (the floor in row 11).
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (stackC Vacant openLeft openRight)
set_option maxRecDepth 12000

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (Steer.span a n).mem u = true := by
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩
private theorem band_a : ∀ n < 0x30, ∃ y ∈ heightsA, y.mem n.toUInt8 = true := by native_decide

/-! ## The map -/

private def told (z : Zone) : Bool := (z.g == 11 && decide (0xE0 ≤ z.x) || z.g == 12 && decide (z.x + z.n ≤ 64)) && decide (z.x + z.n ≤ 256 ∧ z.n ≤ 64) &&
  (z.columns.all fun c => decide (190 ≤ c ∧ c ≤ 196) && (if z.g = 11 then Falling.soles else Falling.soles24).contains (cell 11 c)) &&
  z.rows.all fun q => z.columns.all fun c => decide (q < 7) || (if z.g = 11 then openLeft else openRight).contains (cell q c)
private theorem told_all : ([rowsA, rowsB 0, rowsB 1, rowsB 2, rowsB 3, rowsB 4, rowsB 5, rowsB 6, rowsB 7, lowRows].all fun w => (openFlat w ++ openEdge w).all told) = true := by native_decide

/-- The three parts of the map that he may touch. -/
structure Empty (q : Ram) : Prop where
  hills : HillsBy 19712 q
  vacant : Vacant q
  soled : Falling.Soled q

private theorem place_in {q : Ram} {z : Zone} (g : z.g < 256 ∧ z.x + z.n ≤ 256 ∧ z.n ≤ 64) (h : Has z.place q) :
    65536 * (z.g : Int) + 256 * z.x ≤ placeR q ∧ placeR q < 65536 * (z.g : Int) + 256 * (z.x + z.n) ∧ (q 0x6D).toNat = z.g ∧ z.x ≤ (q 0x86).toNat := by
  have h1 : q 0x6D = z.g.toUInt8 := by simpa [VS.mem] using h (0x6D, .set [z.g.toUInt8]) (by simp [Zone.place])
  have h2 : (Steer.span z.x z.n).mem (q 0x86) = true := h (0x86, Steer.span z.x z.n) (by simp [Zone.place])
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range] at h2
  obtain ⟨k, hk, h2⟩ := h2
  have n1 : (q 0x6D).toNat = z.g := by rw [h1, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have n2 : (q 0x86).toNat = z.x + k := by rw [← h2, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have := (q 0x400).toNat_lt
  unfold placeR; rw [n1, n2]
  omega

private theorem Empty.has {q : Ram} (h : Empty q) {z : Zone} (t : told z = true) (p : Has z.place q) : Has (z.map ++ floorC z) q := by
  simp only [told, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at t
  obtain ⟨⟨⟨g, s⟩, f⟩, rows⟩ := t
  obtain ⟨p1, p2, p3, p4⟩ := place_in ⟨by omega, s⟩ p
  refine Has.app (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨r, hr, hd⟩ := List.mem_flatMap.1 hd
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    have hw := of_decide_eq_true (List.mem_filter.1 hc).2
    obtain ⟨c1, c2⟩ := (f c hc).1
    have v : q (cell r c) = 0 := by
      rcases rows r hr c hc with k | k
      · exact h.hills.behind r (by omega) c c1 c2 (by omega) (by omega)
      · by_cases e : z.g = 11
        · rw [ite_eq_left e] at k
          exact h.vacant.left (by omega) _ (by simpa using k)
        · rw [ite_eq_right e] at k
          exact h.vacant.right (by omega) (by omega) _ (by simpa using k)
    show (VS.set (if c = 189 ∧ 3 ≤ r then [0, 0x61] else [0])).mem (q (cell r c)) = true
    rw [v]; split <;> decide
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    have k := (f c hc).2
    have v : q (cell 11 c) = 0x54 := by
      by_cases e : z.g = 11
      · rw [ite_eq_left e] at k
        have k : cell 11 c ∈ Falling.soles := by simpa using k
        have p6 : q 0x6D = 0x0B := UInt8.toNat_inj.1 (by rw [p3, e]; rfl)
        have p8 : 0xE0 ≤ q 0x86 := UInt8.le_iff_toNat_le.2 (by show 224 ≤ _; omega)
        rcases h.soled.rest with a | a | a | ⟨_, a⟩
        · exact a _ k
        · rw [p6] at a; exact absurd a (by decide)
        · exact absurd (UInt8.lt_of_le_of_lt p8 a) (by decide)
        · exact absurd (UInt8.lt_of_le_of_lt p8 a) (by decide)
      · rw [ite_eq_right e] at k
        exact h.soled.most _ (by simpa using k)
    show (VS.set [0x54]).mem (q (cell 11 c)) = true
    rw [v]; decide

private theorem at_place {q : Ram} {g x n : Nat} (_ : g < 256) {N : Nat} (hN : placeR q = N) (h1 : 65536 * g + 256 * x ≤ N) (h2 : N < 65536 * g + 256 * (x + n)) (hx : x + n ≤ 256) :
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

private theorem zone_of (w : List Nat) {q : Ram} (lo : 778240 ≤ placeR q) (hi : placeR q < 802816) : (∃ z ∈ openFlat w, Has z.place q) ∨ ∃ z ∈ openEdge w, Has z.place q := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ placeR q by omega)
  rw [hN] at lo hi
  by_cases k5 : N < 65536 * 11 + 256 * (0xE0 + 0x13)
  · exact .inl ⟨⟨11, 0xE0, 0x13, w⟩, by simp [openFlat], at_place (by dsimp only; omega) hN (by dsimp only; omega) k5 (by dsimp only; omega)⟩
  by_cases k6 : N < 786432
  · refine .inr ⟨⟨11, 0xF3 + (N / 256 - 0xBF3), 1, w⟩, List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    exact at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  · exact .inl ⟨⟨12, 0, 0x40, w⟩, by simp [openFlat], at_place (by dsimp only; omega) hN (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)⟩

/-! ## The tables, together -/

private theorem high_ok : ∀ z ∈ openFlat rowsA ++ openEdge rowsA, hillOk z heightsA = true := by
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · refine List.all_eq_true.1 flat_a z ?_
    simp only [openFlat, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> simp [flatA]
  · exact List.all_eq_true.1 edge_a z hz
private theorem mid_ok (i : Nat) (hi : i < 8) : ∀ z ∈ openFlat (rowsB i) ++ openEdge (rowsB i), hillOk z [heightB i] = true := by
  intro z hz
  by_cases h5 : i < 5
  · rcases List.mem_append.1 hz with hz | hz
    · refine List.all_eq_true.1 (List.all_eq_true.1 flat_b i (List.mem_range.2 h5)) z ?_
      simp only [openFlat, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp [flatB]
    · exact List.all_eq_true.1 (List.all_eq_true.1 edge_b i (List.mem_range.2 h5)) z hz
  · have m : i ∈ [5, 6, 7] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    rcases List.mem_append.1 hz with hz | hz
    · exact List.all_eq_true.1 (List.all_eq_true.1 open_flat i m) z hz
    · exact List.all_eq_true.1 (List.all_eq_true.1 open_edge i m) z hz

private theorem told_mem {w : List Nat} (hw : w ∈ [rowsA, rowsB 0, rowsB 1, rowsB 2, rowsB 3, rowsB 4, rowsB 5, rowsB 6, rowsB 7, lowRows]) {z : Zone} (hz : z ∈ openFlat w ++ openEdge w) : told z = true :=
  List.all_eq_true.1 (List.all_eq_true.1 told_all w hw) z hz
private theorem out_ok : (((0xB5, VS.set [1]) :: stackC).map fun d : UInt16 × VS => d.1).all (fun a => decide (a < 0x800) && !inRanges floorW a) = true := by native_decide
private theorem thin_floor (a : UInt16) (h : inRanges floorW a = false) : inRanges thinW a = false := by
  simp only [inRanges, floorW, thinW, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩
private theorem eight_out : (0x0E : UInt16) < 0x800 ∧ inRanges thinW 0x0E = false := by decide

section
attribute [local irreducible] late hillPre floorPre

/-- **No wall there**: the collision, from `$B15A` to `$B15D`. -/
theorem open_still {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (H : Empty c.p.ram) (K : Calls c.p.ram) (soft : c.p.ram 0xCE ≤ 0xB4)
    (lo : 778240 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 802816) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ ∀ a, a < 0x800 → inRanges floorW a = false → c'.p.ram a = c.p.ram a := by
  have m := h.mem
  have g4 : (VS.set [0, 4]).mem (c.p.ram 0x714) = true := VS.sub_sound (by native_decide : (gAt late.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (c.p.ram 0x754) = true := VS.sub_sound (by native_decide : (gAt late.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  have rest {y : VS} (my : y.mem (c.p.ram 0xCE) = true) :
      Has [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])] c.p.ram := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, K.eight]
    · simp [VS.mem, K.one]
    · simpa [VS.mem] using K.state
    · exact my
    · simp [VS.mem, K.dry]
    · exact g1
    · exact g4
  have done {c' : Plan.Core} (sm : ∀ a, a < 0x800 → inRanges floorW a = false → c'.p.ram a = c.p.ram a) (a : Here 0xB15D 0xF7 .top c') (e8 : c'.p.ram 0x0E = 8) :
      Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ ∀ a, a < 0x800 → inRanges floorW a = false → c'.p.ram a = c.p.ram a := by
    refine ⟨a, fun d hd => ?_, sm⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, e8]
    have o := List.all_eq_true.1 out_ok d.1 (List.mem_map_of_mem hd)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at o
    rw [sm d.1 o.1 o.2]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, K.one]
    · exact k d hd
  have hill {z : Zone} {ys : List VS} (ok : hillOk z ys = true) (t : told z = true) (p : Has z.place c.p.ram) {y : VS} (hy : y ∈ ys) (my : y.mem (c.p.ram 0xCE) = true) :
      Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ ∀ a, a < 0x800 → inRanges floorW a = false → c'.p.ram a = c.p.ram a := by
    have pre : Has (hillPre z y) c.p.ram := by
      unfold hillPre
      exact Has.sort (Has.app (Has.app p fun d hd => H.has t p d (List.mem_append_left _ hd)) (rest my))
    refine ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags pre h.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨a, _⟩
    exact done (fun i i8 hi => a.same i i8 (thin_floor i hi)) ⟨a.here, a.flags, a.mem, rfl⟩ ((a.same _ eight_out.1 eight_out.2).trans K.eight)
  have n5 := UInt8.le_iff_toNat_le.1 soft
  simp only [show (0xB4 : UInt8).toNat = 180 from rfl] at n5
  by_cases y0 : (c.p.ram 0xCE).toNat < 0x30
  · obtain ⟨v, hv, mv⟩ := band_a (c.p.ram 0xCE).toNat y0
    rw [show (c.p.ram 0xCE).toNat.toUInt8 = c.p.ram 0xCE from UInt8.ofNat_toNat] at mv
    rcases zone_of rowsA lo hi with ⟨z, hz, p⟩ | ⟨z, hz, p⟩
    · exact hill (high_ok z (List.mem_append_left _ hz)) (told_mem (by simp) (List.mem_append_left _ hz)) p hv mv
    · exact hill (high_ok z (List.mem_append_right _ hz)) (told_mem (by simp) (List.mem_append_right _ hz)) p hv mv
  by_cases y1 : (c.p.ram 0xCE).toNat < 0xB0
  · have i8 : ((c.p.ram 0xCE).toNat - 48) / 16 < 8 := by omega
    have mv : (heightB (((c.p.ram 0xCE).toNat - 48) / 16)).mem (c.p.ram 0xCE) = true := span_mem (by omega) (by omega)
    generalize ((c.p.ram 0xCE).toNat - 48) / 16 = i at i8 mv
    have mem : rowsB i ∈ [rowsA, rowsB 0, rowsB 1, rowsB 2, rowsB 3, rowsB 4, rowsB 5, rowsB 6, rowsB 7, lowRows] := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases zone_of (rowsB i) lo hi with ⟨z, hz, p⟩ | ⟨z, hz, p⟩
    · exact hill (mid_ok i i8 z (List.mem_append_left _ hz)) (told_mem mem (List.mem_append_left _ hz)) p (List.mem_singleton.2 rfl) mv
    · exact hill (mid_ok i i8 z (List.mem_append_right _ hz)) (told_mem mem (List.mem_append_right _ hz)) p (List.mem_singleton.2 rfl) mv
  · obtain ⟨z, hz, p⟩ : ∃ z ∈ openFlat lowRows ++ openEdge lowRows, Has z.place c.p.ram := by
      rcases zone_of lowRows lo hi with ⟨z, hz, p⟩ | ⟨z, hz, p⟩
      · exact ⟨z, List.mem_append_left _ hz, p⟩
      · exact ⟨z, List.mem_append_right _ hz, p⟩
    have my : (Steer.span (0xB0 + ((c.p.ram 0xCE).toNat - 0xB0)) 1).mem (c.p.ram 0xCE) = true := span_mem (by omega) (by omega)
    have pre : Has (floorPre z (Steer.span (0xB0 + ((c.p.ram 0xCE).toNat - 0xB0)) 1)) c.p.ram := by
      unfold floorPre
      refine Has.sort (Has.app (fun d hd => ?_) (rest my))
      rw [List.append_assoc] at hd
      exact Has.app p (H.has (told_mem (by simp) hz) p) d hd
    refine ((Area.casesAt (List.all_eq_true.1 floor_all z hz) (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, rfl⟩) h.here h.flags pre h.mem).mono_avoid
      fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
    rintro c' ⟨a, post⟩
    exact done a.same ⟨a.here, a.flags, a.mem, rfl⟩ (by simpa [VS.mem] using post (0x0E, .set [8]) (List.mem_singleton.2 rfl))
end

#print axioms open_still
end Smb.Level.Surface.Arcs
