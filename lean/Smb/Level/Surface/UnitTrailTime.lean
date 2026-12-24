import Smb.Level.Surface.UnitHit
import Smb.Level.Surface.UnitTrailTimeA
import Smb.Level.Surface.UnitTrailTimeB

/-!
# The first half of a frame of normal control: the game timer's digits stay, and `$09` goes up

`to_routine` and `from_collision` once more, with the digits `$7F8`-`$7FA` among the cells that are kept: `to_routine_time`, `from_collision_time`.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Room (lower)

/-- The digits as they were. -/
def Clocked (r r' : Ram) : Prop := ∀ a ∈ timeCells, r' a = r a

theorem time_out : ∀ a ∈ timeCells, a < 0x800 ∧ inRanges moveRanges a = false ∧ inRanges hitRanges a = false ∧ inRanges clockRanges a = false := by
  have : (timeCells.all fun a => decide (a < 0x800) && (!inRanges moveRanges a && (!inRanges hitRanges a && !inRanges clockRanges a))) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

private theorem cell_clock : ∀ a ∈ cells, a < 0x800 ∧ inRanges clockRanges a = false := by
  have : (cells.all fun a => decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem stack_plain : plain ((0x0E, .set [8]) :: stackC) = true := by native_decide
private theorem body_plain : plain bodyC = true := by native_decide
private theorem st_all : ∀ d ∈ stSteer, d.1 ∈ all := by
  have : (stSteer.all fun d => all.contains d.1) = true := by native_decide
  intro d hd; simpa using List.all_eq_true.1 this d hd
theorem allT_all {a : UInt16} (h : a ∈ all) : a ∈ allT := List.mem_append_left _ h
theorem allT_time {a : UInt16} (h : a ∈ timeCells) : a ∈ allT := List.mem_append_right _ (List.mem_cons_of_mem _ h)
theorem allT_nine : (0x09 : UInt16) ∈ allT := List.mem_append_right _ List.mem_cons_self
private theorem nine_out : ∀ a ∈ allT, a ∈ cells ∨ a ∈ timeCells ∨ a ∈ ticks → a ≠ 0x09 := by
  have : (allT.all fun a => !(cells.contains a || timeCells.contains a || ticks.contains a) || a != 0x09) = true := by native_decide
  intro a ha k e
  have := List.all_eq_true.1 this a ha
  subst e
  simp at this
  rcases k with k | k | k
  · exact this.1.1 k
  · exact this.1.2 k
  · exact this.2 k

section
attribute [local irreducible] late cells all ticks

theorem from_gate_time {c : Plan.Core} (f : late.Fit (gateBox stSteer) c) :
    Thru late.spec V c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨
      (Steers c.p.ram c' ∧ Clocked c.p.ram c'.p.ram ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1) := by
  refine (Area.trip late_limits (Area.routine late_loader) timeJs _ _ _ _ time_head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact True.intro
      rcases List.mem_cons.1 hj with rfl | hj
      · exact True.intro
      · rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a b m e s t =>
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    have h2 : y = x := h2
    subst h2
    rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
    · exact .inl ⟨⟨a, b, m, e, s, fun a ha => (h1.trans t).1 a (allT_all ha)⟩, (h1.trans t).1 _ allT_nine⟩
    · obtain ⟨_, _, _, _, t⟩ := Trip.must t
      cases t.1
  | fit l e box s t =>
    obtain rfl := Option.some.inj e
    obtain ⟨b, hb, f'⟩ := box
    obtain rfl := List.mem_singleton.1 hb
    obtain ⟨h, k⟩ := Here.of_fit (x := .top) f'
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    have h2 : y = x := h2
    subst h2
    obtain ⟨p, q, h3, d, t⟩ := Trip.goes t
    have d : Ticked p q := d
    have st : ∀ a ∈ allT, p a = c.p.ram a := (h1.trans h3).1
    obtain ⟨p', q', h4, d', t⟩ := Trip.must t
    have d' : Counted p' q' := d'
    have t' := t
    have t : ∀ a ∈ allT, a ≠ 0x09 → c'.p.ram a = q a := fun a ha n => (t.2.1 a ha).trans ((d'.2 a n).trans (h4.1 a ha))
    have t9 : c'.p.ram 0x09 = q 0x09 + 1 := (t'.2.1 _ allT_nine).trans (by rw [d'.1, h4.1 _ allT_nine])
    have nc {a : UInt16} (ha : a ∈ cells) : a ≠ 0x09 := nine_out a (allT_all (all_cell ha)) (.inl ha)
    have nk {a : UInt16} (ha : a ∈ ticks) : a ≠ 0x09 := nine_out a (allT_all (all_tick ha)) (.inr (.inr ha))
    have nt {a : UInt16} (ha : a ∈ timeCells) : a ≠ 0x09 := nine_out a (allT_time ha) (.inr (.inl ha))
    refine .inr ⟨⟨h, fun d hd => k.unsort stack_plain d (List.mem_cons_of_mem _ hd), s, fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_, ?_⟩
    · have := cell_clock a ha
      exact (t a (allT_all (all_cell ha)) (nc ha)).trans ((d.same a this.1 this.2).trans (st a (allT_all (all_cell ha))))
    · rw [t a (allT_all (all_tick ha)) (nk ha), d.ticks a ha, st a (allT_all (all_tick ha))]
    · have o := time_out a ha
      exact (t a (allT_time ha) (nt ha)).trans ((d.same a o.1 o.2.2.2).trans (st a (allT_time ha)))
    · rw [t9, d.same _ (by decide) (by decide), st _ allT_nine]

/-- **From the start of a frame to his routine**, or a paused frame. -/
theorem to_routine_time {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨
      (Steers c.p.ram c' ∧ Clocked c.p.ram c'.p.ram ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1) := by
  refine (late.start time_start h hf h2 m).bind fun c1 R => ?_
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ time_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ a ∈ allT, c2.p.ram a = c.p.ram a := fun a ha => (t.2.1 a ha).trans (R.same a (List.mem_append_right _ ha))
    have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
    have f3 : late.Fit (gateBox stSteer) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (allT_all (st_all d hd))]; exact st d hd
    refine (Thru.drop (from_gate_time f3)).mono fun c3 => ?_
    rintro (⟨k, k9⟩ | ⟨k, kt, k9⟩)
    · exact .inl ⟨{ k with saved := fun a ha => (k.saved a ha).trans (s2 a ha), same := fun a ha => (k.same a ha).trans (w2 a (allT_all ha)) }, k9.trans (w2 _ allT_nine)⟩
    · exact .inr ⟨{ k with
        saved := fun a ha => (k.saved a ha).trans (s2 a ha), same := fun a ha => (k.same a ha).trans (w2 a (allT_all (all_cell ha)))
        ticks := fun a ha => by rw [k.ticks a ha, w2 a (allT_all (all_tick ha))] }, fun a ha => (kt a ha).trans (w2 a (allT_time ha)), by rw [k9, w2 _ allT_nine]⟩

/-- **Behind his collision**: to the enemies. -/
theorem from_collision_time {c : Plan.Core} (h : Here 0xB15D 0xF7 .top c) (k : Has backC c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAEF6 0xF9 .top c' ∧ Has bodyC c'.p.ram ∧ (∀ a ∈ all, c'.p.ram a = c.p.ram a) ∧ (∀ a ∈ saved, c'.p.ram a = c.p.ram a) ∧
      Clocked c.p.ram c'.p.ram ∧ c'.p.ram 0x09 = c.p.ram 0x09 :=
  (way (m := headT) time_back h k).mono fun _ ⟨h, b, s, t⟩ => ⟨h, b.unsort body_plain, fun a ha => s a (allT_all ha), t, fun a ha => s a (allT_time ha), s _ allT_nine⟩
end

#print axioms to_routine_time
#print axioms from_collision_time
end Smb.Level.Surface.Steer
