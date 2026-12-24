import Smb.Level.Surface.OpenFlat
import Smb.Level.Surface.OpenEdge

/-!
# In the open, low down, the collision does nothing

Between the stairs and the pole's block (pixels 3040 to 3154) there is nothing in rows 7 to 10. With `$CE` from `$97` to `$AF` that is all that his head, his feet and his sides look at. So the
collision only sets his state `$1D` to 1 or 2, its scratch, and `$490`: `open_run`, for a Mario of any size, crouching or not, on his way up or down. At the pixels 3155 to 3157 it is so too with `$CE` up
to `$9F`: his right side touches the pole there, and he is not near enough to take hold of it. The map is a premise, `Vacant`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Soon

/-- What is asked of the map: rows 7 to 10 of the columns that he can touch, with the place he has. -/
structure Vacant (r : Ram) : Prop where
  left : placeR r < 786432 → ∀ a ∈ openLeft, r a = 0
  right : 786432 ≤ placeR r → placeR r < 807680 → ∀ a ∈ openRight, r a = 0
  pole : 807680 ≤ placeR r → Has openPole r

private theorem low_band {u : UInt8} (a : 0x97 ≤ u) (b : u < 0xB0) : (∃ y ∈ openBands, y.mem u = true) ∧ (u < 0xA0 → ∃ y ∈ poleBands, y.mem u = true) := by
  have : ∀ n < 0xB0, 0x97 ≤ n → (∃ y ∈ openBands, y.mem n.toUInt8 = true) ∧ (n < 0xA0 → ∃ y ∈ poleBands, y.mem n.toUInt8 = true) := by native_decide
  have := this u.toNat (UInt8.lt_iff_toNat_lt.1 b) (UInt8.le_iff_toNat_le.1 a)
  rw [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at this
  exact ⟨this.1, fun k => this.2 (UInt8.lt_iff_toNat_lt.1 k)⟩

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (span a n).mem u = true := by
  simp only [span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

private theorem stack_out : ∀ d ∈ (0x0E, VS.set [4, 8]) :: (0xB5, VS.set [1]) :: stackC, d.1 < 0x800 ∧ inRanges openW d.1 = false := by decide

theorem open_pre {q : Ram} (m : late.Mem q) (O : Vacant q) (lo : 778240 ≤ placeR q) (hi : placeR q < 808448) (e8 : q 0x0E = 8) (one : q 0xB5 = 1)
    (st : q 0x1D = 0 ∨ q 0x1D = 1 ∨ q 0x1D = 2) (a : 0x97 ≤ q 0xCE) (b : q 0xCE < 0xB0) (by_ : 807680 ≤ placeR q → q 0xCE < 0xA0) (dry : q 0x704 = 0) :
    ∃ p ys, openOk p ys = true ∧ ∃ y ∈ ys, Has (openPre p y) q := by
  obtain ⟨⟨y, hy, my⟩, B⟩ := low_band a b
  have g4 : (VS.set [0, 4]).mem (q 0x714) = true := VS.sub_sound (by native_decide : (gAt late.G 0x714).sub (.set [0, 4]) = true) (m.glob 0x714)
  have g1 : (VS.set [0, 1]).mem (q 0x754) = true := VS.sub_sound (by native_decide : (gAt late.G 0x754).sub (.set [0, 1]) = true) (m.glob 0x754)
  have rest {y : VS} (my : y.mem (q 0xCE) = true) :
      Has [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])] q := by
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, e8]
    · simp [VS.mem, one]
    · simpa [VS.mem] using st
    · exact my
    · simp [VS.mem, dry]
    · exact g1
    · exact g4
  have f4 := (q 0x400).toNat_lt
  have f8 := (q 0x86).toNat_lt
  have map {l : List UInt16} (h : ∀ a ∈ l, q a = 0) : Has (l.map (·, .set [0])) q := fun d hd => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    simp [VS.mem, h a ha]
  have at_ {p : UInt8} {X : VS} (hp : q 0x6D = p) (hx : X.mem (q 0x86) = true) : Has [(0x6D, .set [p]), (0x86, X)] q := fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, hp]
    · exact hx
  have pl : placeR q = (((q 0x6D).toNat * 65536 + (q 0x86).toNat * 256 + (q 0x400).toNat : Nat) : Int) := rfl
  by_cases k : placeR q < 786432
  · have l := map (O.left k)
    have pg : q 0x6D = 0x0B := UInt8.toNat_inj.1 (by show _ = 11; omega)
    have pn : (q 0x6D).toNat = 11 := by rw [pg]; rfl
    by_cases z : (q 0x86).toNat < 0xF3
    · exact ⟨_, _, open_left, y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) l) (rest my))⟩
    · exact ⟨_, _, List.all_eq_true.1 open_edge (span (0xF3 + ((q 0x86).toNat - 0xF3)) 1) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩),
        y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) l) (rest my))⟩
  have pg : q 0x6D = 0x0C := UInt8.toNat_inj.1 (by show _ = 12; omega)
  have pn : (q 0x6D).toNat = 12 := by rw [pg]; rfl
  by_cases k' : placeR q < 807680
  · exact ⟨_, _, open_right, y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) (map (O.right (by omega) k'))) (rest my))⟩
  · obtain ⟨y, hy, my⟩ := B (by_ (by omega))
    exact ⟨_, _, List.all_eq_true.1 open_pole (span (0x53 + ((q 0x86).toNat - 0x53)) 1) (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩),
      y, hy, Has.sort (Has.app (Has.app (at_ pg (span_mem (by omega) (by omega))) (O.pole (by omega))) (rest my))⟩

section
attribute [local irreducible] late openPre

/-- **The collision in the open**, from `$B15A` to `$B15D`: he is in the air, and everything else is as it was. -/
theorem open_run {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (O : Vacant c.p.ram) (lo : 778240 ≤ placeR c.p.ram) (hi : placeR c.p.ram < 808448)
    (e8 : c.p.ram 0x0E = 8) (one : c.p.ram 0xB5 = 1) (st : c.p.ram 0x1D = 0 ∨ c.p.ram 0x1D = 1 ∨ c.p.ram 0x1D = 2) (a : 0x97 ≤ c.p.ram 0xCE) (b : c.p.ram 0xCE < 0xB0)
    (by_ : 807680 ≤ placeR c.p.ram → c.p.ram 0xCE < 0xA0) (dry : c.p.ram 0x704 = 0) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has backC c'.p.ram ∧ (c'.p.ram 0x1D = 1 ∨ c'.p.ram 0x1D = 2) ∧
      ∀ a, a < 0x800 → inRanges openW a = false → c'.p.ram a = c.p.ram a := by
  obtain ⟨p, ys, ok, y, hy, pre⟩ := open_pre h.mem O lo hi e8 one st a b by_ dry
  refine ((Area.casesAt ok (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags pre h.mem).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨a, post⟩
  have w : Has backC c.p.ram := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, e8]
    rcases List.mem_cons.1 hd with rfl | hd
    · simp [VS.mem, one]
    · exact k d hd
  exact ⟨⟨a.here, a.flags, a.mem, rfl⟩, w.same fun d hd => a.same _ (stack_out d hd).1 (stack_out d hd).2,
    by simpa [VS.mem] using post (0x1D, .set [1, 2]) (List.mem_singleton.2 rfl), a.same⟩
end

#print axioms open_run
end Smb.Level.Surface.Steer
