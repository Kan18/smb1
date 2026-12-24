import Smb.Level.Surface.StandHead
import Smb.Level.Surface.RoverStep

/-!
# From the start of a frame to the collision, with cells that his movement writes too

`stride_with` keeps cells `w` from the start of the frame to the collision, but none that his movement may write (`Follows.out`). The loader's count `$73D` is one of those. `stride_by` says of any `w` that
they are as they were in front of his movement; what that does to them is `Moved`. The proofs are those of `to_routine_with` and `stride_with`.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Room (lower)
open Smb.Level.Surface.Soon

/-- What `to_routine_by` asks for the cells `w`. -/
structure Heads (w : List UInt16) : Prop where
  start : startL w = true
  gate : gateL w = true
  head : routineL w = true
  clear : ∀ a ∈ w, a < 0x800 ∧ inRanges clockRanges a = false ∧ a ≠ 9
theorem Follows.heads {w : List UInt16} (F : Follows w) : Heads w := ⟨F.start, F.gate, F.head, fun a ha => ⟨(F.clear a ha).1, (F.clear a ha).2.1, (F.clear a ha).2.2.2⟩⟩

private theorem cell_clock : ∀ a ∈ cells, a < 0x800 ∧ inRanges clockRanges a = false := by
  have : (cells.all fun a => decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem stack_plain : plain ((0x0E, .set [8]) :: stackC) = true := by native_decide
private theorem st_all : ∀ d ∈ stSteer, d.1 ∈ all := by
  have : (stSteer.all fun d => all.contains d.1) = true := by native_decide
  intro d hd; simpa using List.all_eq_true.1 this d hd
private theorem cell_nine : ∀ a ∈ all ++ timeCells, a ≠ 0x09 := by
  have : ((all ++ timeCells).all fun a => a != 0x09) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

section
attribute [local irreducible] late cells all ticks

/-- `to_routine_with` for cells that his movement may write. -/
theorem to_routine_by {w : List UInt16} (F : Heads w) {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24)
    (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6) (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09 ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a) ∨
      (Steers c.p.ram c' ∧ Clocked c.p.ram c'.p.ram ∧ c'.p.ram 0x09 = c.p.ram 0x09 + 1 ∧ ∀ a ∈ w, c'.p.ram a = c.p.ram a) := by
  have inT {a : UInt16} (h : a ∈ allT) : a ∈ allT ++ w := List.mem_append_left _ h
  have inW {a : UInt16} (h : a ∈ w) : a ∈ allT ++ w := List.mem_append_right _ h
  refine (late.start F.start h hf h2 m).bind fun c1 R => ?_
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ F.gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ a ∈ allT ++ w, c2.p.ram a = c.p.ram a := fun a ha => (t.2.1 a ha).trans (R.same a (List.mem_append_right _ ha))
    have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
    have f3 : late.Fit (gateBox stSteer) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (inT (allT_all (st_all d hd)))]; exact st d hd
    refine (Thru.drop (Area.trip late_limits (Area.routine late_loader) (lowJs w) _ _ _ _ F.head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f3
      (Needs2.trivial (fun j hj r => by
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        rcases List.mem_cons.1 hj with rfl | hj
        · exact True.intro
        · rw [List.mem_singleton.1 hj]; exact True.intro) _))).mono fun c' T => ?_
    cases T with
    | done a b m e s t =>
      obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
      have h2 : y = x := h2
      subst h2
      rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
      · have k : ∀ a ∈ allT ++ w, c'.p.ram a = c.p.ram a := fun a ha => ((h1.trans t).1 a ha).trans (w2 a ha)
        exact .inl ⟨⟨a, b, m, e, fun a ha => (s a ha).trans (s2 a ha), fun a ha => k a (inT (allT_all ha))⟩, k _ (inT allT_nine), fun a ha => k a (inW ha)⟩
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
      have st : ∀ a ∈ allT ++ w, p a = c.p.ram a := fun a ha => ((h1.trans h3).1 a ha).trans (w2 a ha)
      obtain ⟨p', q', h4, d', t⟩ := Trip.must t
      have d' : Counted p' q' := d'
      have t' := t
      have t : ∀ a ∈ allT ++ w, a ≠ 0x09 → c'.p.ram a = q a := fun a ha n => (t.2.1 a ha).trans ((d'.2 a n).trans (h4.1 a ha))
      have t9 : c'.p.ram 0x09 = q 0x09 + 1 := (t'.2.1 _ (inT allT_nine)).trans (by rw [d'.1, h4.1 _ (inT allT_nine)])
      have na {a : UInt16} (ha : a ∈ all) : a ≠ 0x09 := cell_nine a (List.mem_append_left _ ha)
      refine .inr ⟨⟨h, fun d hd => k.unsort stack_plain d (List.mem_cons_of_mem _ hd), fun a ha => (s a ha).trans (s2 a ha), fun a ha => ?_, fun a ha => ?_⟩, fun a ha => ?_, ?_, fun a ha => ?_⟩
      · have := cell_clock a ha
        exact (t a (inT (allT_all (all_cell ha))) (na (all_cell ha))).trans ((d.same a this.1 this.2).trans (st a (inT (allT_all (all_cell ha)))))
      · rw [t a (inT (allT_all (all_tick ha))) (na (all_tick ha)), d.ticks a ha, st a (inT (allT_all (all_tick ha)))]
      · have o := time_out a ha
        exact (t a (inT (allT_time ha)) (cell_nine a (List.mem_append_right _ ha))).trans ((d.same a o.1 o.2.2.2).trans (st a (inT (allT_time ha))))
      · rw [t9, d.same _ (by decide) (by decide), st _ (inT allT_nine)]
      · have o := F.clear a ha
        exact (t a (inW ha) o.2.2).trans ((d.same a o.1 o.2.1).trans (st a (inW ha)))
end

private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ foes := by
  have : (allKept.held.all fun i => foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, (a < 0x800 ∧ inRanges moveRanges a = false) ∧ inRanges hitRanges a = false := by decide

variable {c : Plan.Core}

/-- `stride_with` for cells that his movement may write: they are as they were in front of it. -/
theorem stride_by {w : List UInt16} (F : Heads w) (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => (Halted c.p.ram c' ∧ c'.p.ram 0x09 = c.p.ram 0x09) ∨ ∃ s, Strides c.p.ram s c' ∧ ∀ a ∈ w, s a = c.p.ram a := by
  refine (to_routine_by F h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, k9, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl ⟨k, k9⟩)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes c1 k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨h', k2, m2⟩, bx⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1.1 (saved_out i hi).1.2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · exact kl a ha

/-- The scene with the loader's count. -/
abbrev due : List UInt16 := 0x73D :: scene
theorem due_heads : Heads due where
  start := scene_start
  gate := scene_gate
  head := scene_routine
  clear := by
    have : (due.all fun a => decide (a < 0x800) && !inRanges clockRanges a && a != 9) = true := by native_decide
    intro a ha; simpa [and_assoc] using List.all_eq_true.1 this a ha

#print axioms stride_by
end Smb.Level.Surface.Steer
