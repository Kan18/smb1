import Smb.Level.Surface.UnitHitA
import Smb.Level.Surface.UnitHitB
import Smb.Level.Surface.UnitHitC
import Smb.Level.Surface.UnitSteerCells

/-!
# His collision by the pole, in `late`

`the_hit`: from `$B15A` to `$B15D`, near the pole (`Site`) and not deep in the floor (`Soft4`). The table of `UnitHitCases` gives the area's memory, the flags and that the
run is sound; `collision_run` and `hold_run` give the values: `collided`, or, if `Holds`, the grab. Landings, walls and the foot of the pole are inside `collided`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play

/-- At most 4 pixels in the floor, and there not on the way up. On a path by the pole this is proved (`Site.near`). -/
def Soft4 (q : Ram) : Prop := q 0xCE ≤ 0xB4 ∧ (0xB0 ≤ q 0xCE → q 0x9F < 0x80)

theorem soft_of {c : Foot} {q : Ram} {y : Smb.Bound.Opening33.X} (inv : Round.Inv c ∧ Level c) (s : Site q) (mv : Round.Treads c y (placeR q) (airOf q)) : Soft4 q := by
  rcases Site.near inv s mv with a | a
  · exact ⟨a.y2, a.dn⟩
  · have := a.y
    refine ⟨by bv_decide, fun h => ?_⟩
    exfalso; bv_decide

theorem near_of {q : Ram} (s : Site q) (d : Soft4 q) : Ready q ∨ Above q := by
  rcases u8_split (q 0xCE) 0xA0 with h | h
  · exact .inr ⟨s.high, s.page, s.x1, s.x3, h, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩
  · exact .inl ⟨s.low, s.page, s.x1, s.x2, h, d.1, d.2, s.spring, s.size, s.crouch, s.dry, s.screen, s.live, s.engine⟩

theorem collided_other (r : Ram) {i : UInt16} (h : bgcW.contains i = false) (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : collided r i = r i := by
  unfold collided; split
  · exact (footApply_other _ _ h).trans (bgcPre_other r h1 h2)
  · exact bgcApply_keep _ h

/-- **What the collision does to his cells.** -/
inductive Hit (q v : Ram) : Prop
  /-- He walks, falls, lands or is stopped. -/
  | free (off : ¬ Holds q) (cells : ∀ i, bgcOut i = false → v i = collided q i)
  /-- He takes hold of the pole: `$0E` = 4, `$1D` = 3. -/
  | pole (on : Holds q) (held : ∃ s t : Plain, s.ram = q ∧ t.ram = v ∧ Held s t)

/-! ## The case of the table -/

private theorem span_mem {a n : Nat} {u : UInt8} (h1 : a ≤ u.toNat) (h2 : u.toNat < a + n) : (span a n).mem u = true := by
  simp only [span, VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_map, List.mem_range]
  exact ⟨u.toNat - a, by omega, by rw [show a + (u.toNat - a) = u.toNat by omega]; exact UInt8.ofNat_toNat⟩

private theorem height_in {u : UInt8} (h : u ≤ 0xB4) : ∃ y ∈ heights8, y.mem u = true := by
  have : ∀ n < 0xB5, ∃ y ∈ heights8, y.mem n.toUInt8 = true := by native_decide
  have k := UInt8.le_iff_toNat_le.1 h
  have := this u.toNat (by simpa using Nat.lt_succ_of_le k)
  rwa [show u.toNat.toUInt8 = u from UInt8.ofNat_toNat] at this

private theorem map_kinds : ∀ d ∈ mapC, (shaft d.1 = true ∧ d.2 = .set [0, 0x24, 0x25]) ∨ (footing d.1 = true ∧ d.2 = .set [poleMap d.1]) := by
  intro d hd
  unfold mapC at hd
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.1 hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  have key : ∀ r < 13, ∀ c ∈ columnsC r, (r < 8 → shaft (0x500 + 16 * r + c).toUInt16 = true) ∧ (¬ r < 8 → footing (0x500 + 16 * r + c).toUInt16 = true) := by native_decide
  have k := key r (List.mem_range.1 hr) c hc
  by_cases h : r < 8
  · exact .inl ⟨k.1 h, by simp only [h, ite_true]⟩
  · exact .inr ⟨k.2 h, by simp only [h, ite_false]⟩

theorem Site.pre {q : Ram} (s : Site q) (m : late.Mem q) (d : Soft4 q) : ∃ z ∈ sizesC, ∃ y ∈ heights8, Has (hitPre z y) q := by
  obtain ⟨y, hy, my⟩ := height_in d.1
  have x : (span 0x40 0x33).mem (q 0x86) = true := span_mem (UInt8.le_iff_toNat_le.1 s.x1) (UInt8.lt_iff_toNat_lt.1 s.x3)
  have g : q 0x714 = 0 ∨ q 0x714 = 4 := by
    have ok : (gAt late.G 0x714).sub (.set [0, 4]) = true := by native_decide
    simpa [VS.mem] using VS.sub_sound ok (m.glob 0x714)
  have sz : ∃ z ∈ sizesC, q 0x754 = z.1 ∧ q 0x714 = z.2 := by
    have two : q 0x754 = 0 ∨ q 0x754 = 1 := by have := s.size; bv_decide
    rcases two with e | e
    · rcases g with g | g
      · exact ⟨(0, 0), by decide, e, g⟩
      · exact ⟨(0, 4), by decide, e, g⟩
    · exact ⟨(1, 0), by decide, e, s.crouch.resolve_right fun h => by rw [h] at e; cases e⟩
  obtain ⟨z, hz, e1, e2⟩ := sz
  refine ⟨z, hz, y, hy, Has.sort fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · rcases map_kinds d hd with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
    · rcases s.high _ h with k | k | k <;> rw [k] <;> decide
    · rw [s.low _ h]; simp [VS.mem]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, s.engine]
    · simp [VS.mem, s.screen]
    · simp [VS.mem, s.page]
    · exact x
    · exact my
    · simp [VS.mem, s.dry]
    · simp [VS.mem, s.spring]
    · simp [VS.mem, s.live]
    · simp [VS.mem, e1]
    · simp [VS.mem, e2]

private theorem stack_hit : ∀ d ∈ stackC, d.1 < 0x800 ∧ inRanges hitRanges d.1 = false := by decide

section
attribute [local irreducible] late hitPre

theorem hit_table {z : UInt8 × UInt8} (hz : z ∈ sizesC) : late.casesOk hitR 0xB15A 0xB15D 0xF7 hitRanges (hitCases z) = true := by
  simp only [sizesC, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact hit_tableA
  · exact hit_tableB
  · exact hit_tableC

/-- **The collision by the pole**, from `$B15A` to `$B15D`. -/
theorem the_hit {c : Plan.Core} (h : Here 0xB15A 0xF7 .top c) (k : Has stackC c.p.ram) (s : Site c.p.ram) (d : Soft4 c.p.ram) :
    Thru late.spec V c fun c' => Here 0xB15D 0xF7 .top c' ∧ Has backC c'.p.ram ∧ Hit c.p.ram c'.p.ram ∧
      ∀ a, a < 0x800 → inRanges hitRanges a = false → c'.p.ram a = c.p.ram a := by
  obtain ⟨z, hz, y, hy, pre⟩ := Site.pre s h.mem d
  have irq : (c.p.regs.p &&& 4 == 0) = false := by simpa using h.here.i
  have at_ := near_of s d
  have run := Area.casesAt (hit_table hz) (List.mem_map.2 ⟨y, hy, rfl⟩) h.here h.flags pre h.mem
  have val : ((CPU.runTo (σ := Plain) 0xB15D 1210).run c.p).2.regs.pc = 0xB15D ∧ ((CPU.runTo (σ := Plain) 0xB15D 1210).run c.p).2.bad = false ∧
      Hit c.p.ram ((CPU.runTo (σ := Plain) 0xB15D 1210).run c.p).2.ram := by
    by_cases o : Holds c.p.ram
    · have b := hold_run c.p h.here.code h.here.pc h.here.sp irq h.here.bad at_ o
      exact ⟨b.pc, b.ok, .pole o ⟨_, _, rfl, rfl, b⟩⟩
    · obtain ⟨b1, _, _, b4, _, b6⟩ := collision_run c.p h.here.code h.here.pc h.here.sp irq h.here.bad at_ o
      exact ⟨b1, b4, .free o b6⟩
  refine ((run.value (b := 0xB15D) (Z := fun p => Hit c.p.ram p.ram) List.mem_cons_self (fun _ a => a.1.here.pc) ⟨_, rfl, val⟩).mono_avoid
    fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨a, _⟩, hit⟩
  have keep := k.same (r' := c'.p.ram) fun d hd => a.same _ (stack_hit d hd).1 (stack_hit d hd).2
  have eng : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 8 := by
    cases hit with
    | free _ e => right; rw [e _ (by decide)]; exact (collided_other c.p.ram (by decide) (by decide) (by decide)).trans s.engine
    | pole _ e => obtain ⟨_, t, _, e, b⟩ := e; left; rw [← e]; exact b.routine
  refine ⟨⟨a.here, a.flags, a.mem, rfl⟩, fun d hd => ?_, hit, a.same⟩
  rcases List.mem_cons.1 hd with rfl | hd
  · simpa [VS.mem] using eng
  rcases List.mem_cons.1 hd with rfl | hd
  · simp [VS.mem, a.same 0xB5 (by decide) (by decide), s.screen]
  · exact keep d hd
end

#print axioms the_hit
end Smb.Level.Surface.Steer
