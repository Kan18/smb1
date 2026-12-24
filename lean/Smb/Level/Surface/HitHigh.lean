import Smb.Level.Surface.ArcHills
import Smb.Level.Surface.AboveRun
import Smb.Level.Surface.UnitHold

/-!
# Above the screen, and high up over the stairs, the collision leaves him alone

`Lofty q`: he is above the screen, or over the stairs with `$CE` below `$30`. `lofty_run`: from behind his movement to the enemies his place, his height, his speeds and the screen's edges (`floatL`) stay:
no wall pushes him there. The tables are those of `ArcHills` (`flat_a`, `edge_a`).
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (stackC stSteer behind_of skyW skyC sky_run)
set_option maxRecDepth 12000

/-! ## The zones of `ArcHills`, whose lemmas are private there -/

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (Steer.span a n).mem u = true := by
  simp only [Steer.span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩
private theorem band_a : ∀ n < 0x30, ∃ y ∈ heightsA, y.mem n.toUInt8 = true := by native_decide
private def good (z : Zone) : Bool := z.rows.all fun q => decide (q < 8) && z.columns.all fun c => decide (179 ≤ c ∧ c ≤ 196) && (decide (q < 3) || decide (189 ≤ c))
private theorem good_a : ∀ z ∈ flatA ++ edgeA, good z = true := by native_decide
private def slim (z : Zone) : Bool := decide (z.g < 256 ∧ z.x + z.n ≤ 256 ∧ z.n ≤ 64)
private theorem slim_a : ∀ z ∈ flatA ++ edgeA, slim z = true := by native_decide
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

private theorem back_out : ∀ d ∈ Steer.backC, d.1 < 0x800 ∧ inRanges thinW d.1 = false := by decide

section
attribute [local irreducible] late hillPre
/-- `hill_run` high up: only the collision's scratch, `$1D` and `$490` change. -/
theorem high_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (H : HillsBy 19712 c.p.ram) (K : Calls c.p.ram) (y : c.p.ram 0xCE < 0x30)
    (lo : 733952 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 802816) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has Steer.backC c'.p.ram ∧ ∀ a, a < 0x800 → inRanges thinW a = false → c'.p.ram a = c.p.ram a := by
  have w : Has Steer.backC c.p.ram := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, K.eight]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, K.one]
    · exact k d hd
  obtain ⟨z, hz, p⟩ := zone_a lo hi
  obtain ⟨v, hv, mv⟩ := band_a (c.p.ram 0xCE).toNat (UInt8.lt_iff_toNat_lt.1 y)
  rw [show (c.p.ram 0xCE).toNat.toUInt8 = c.p.ram 0xCE from UInt8.ofNat_toNat] at mv
  have ok : hillOk z heightsA = true := by
    rcases List.mem_append.1 hz with hz | hz
    · exact List.all_eq_true.1 flat_a z hz
    · exact List.all_eq_true.1 edge_a z hz
  refine ((Area.casesAt ok (List.mem_map.2 ⟨v, hv, rfl⟩) h.here h.flags (hill_pre h.mem H K ⟨good_a z hz, slim_a z hz⟩ p mv) h.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨a, _⟩
  exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, w.same fun d hd => a.same _ (back_out d hd).1 (back_out d hd).2, a.same⟩
end

/-- **He is above the screen, or high up over the stairs.** -/
def Lofty (q : Ram) : Prop := q 0xB5 = 0 ∨ q 0xB5 = 1 ∧ q 0xCE < 0x30 ∧ 733952 ≤ placeR q ∧ placeR q < 802816

def floatL : List UInt16 := [0xB5, 0xCE, 0x416, 0x9F, 0x433, 0x709, 0x70A, 0x6D, 0x86, 0x400, 0x71A, 0x71C]
private theorem float_all : ∀ a ∈ floatL, a ∈ Steer.all := by
  have : (floatL.all fun a => Steer.all.contains a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem sky_out : (((bodyC.map fun d : UInt16 × VS => d.1) ++ floatL ++ [0x0E, 0x70B, 0x747, 0x791, 9]).all fun a => decide (a < 0x800) && !inRanges skyW a) = true := by native_decide

/-- **From behind his movement to the enemies**: nothing moves him, up, down or aside. -/
theorem lofty_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (st : Has stSteer c.p.ram) (H : HillsBy 19712 c.p.ram)
    (s : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (dry : c.p.ram 0x704 = 0) (L : Lofty c.p.ram) :
    Thru late.spec V c fun d => Here 0xAEF6 0xF9 .top d ∧ Has bodyC d.p.ram ∧ ∀ a ∈ floatL ++ [0x0E, 0x70B, 0x747, 0x791], d.p.ram a = c.p.ram a := by
  have e8 : c.p.ram 0x0E = 8 := by simpa [VS.mem] using st (0x0E, .set [8]) (by simp [stSteer])
  rcases L with z | ⟨one, y, lo, hi⟩
  · have bh := behind_of k st
    refine (sky_run h fun d hd => ?_).mono fun d ⟨h', s', _⟩ => ?_
    · simp only [skyC, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [VS.mem, z]
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
      · exact bh _ (by simp [Falling.behindC, Falling.homeC])
    · have e := clear_of s' sky_out
      refine ⟨h', fun x hx => ?_, fun a ha => e a ?_⟩
      · rw [e x.1 (by simp only [List.mem_append]; exact .inl (.inl (List.mem_map_of_mem hx)))]
        exact bh x (by simp only [Falling.behindC, List.mem_cons, List.mem_append]; exact .inr (.inr (.inr (.inr hx))))
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
        rcases ha with ha | ha | ha | ha | ha
        · exact .inl (.inr ha)
        all_goals simp [ha]
  · refine (high_run h k H ⟨e8, one, s, dry⟩ y lo hi).bind fun c3 ⟨h3, k3, o⟩ => (Steer.from_collision_time h3 k3).mono fun c4 ⟨h4, b, a4, _⟩ => ⟨h4, b, fun a ha => ?_⟩
    have m : a ∈ Steer.all := by
      rcases List.mem_append.1 ha with ha | ha
      · exact float_all a ha
      · exact (by have : (([0x0E, 0x70B, 0x747, 0x791] : List UInt16).all fun a => Steer.all.contains a) = true := by native_decide
                  simpa using List.all_eq_true.1 this a ha)
    exact (a4 a m).trans (o a (by revert a; decide) (by revert a; decide))

#print axioms lofty_run
end Smb.Level.Surface.Arcs
