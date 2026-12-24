import Smb.Level.Surface.UnitSteerChecks
import Smb.Level.Fall

/-!
# A frame of normal control: up to his routine, and behind his collision

`to_routine`: from `$808F` a paused frame ends at `$8178` with everything of `all` as it was, and any other gets to `$B0E9`, his routine, with `cells` as they were and the
timers `ticks` one lower (`Steers`). `the_move`: from there `Thru.move`, with the area's memory and the stack kept. `from_collision`: from `$B15D` to the enemies at `$AEF6`,
everything of `all` kept. What is between `$B15A` and `$B15D` is his collision (`frame_run`).
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Room (lower)

/-- A paused frame, at its end. -/
structure Halted (r : Ram) (c : Plan.Core) : Prop where
  here : At 0x8178 0xFB c
  flags : c.p.regs.p &&& 0x3C = 0x24
  mem : late.Mem c.p.ram
  two : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6
  saved : ∀ a ∈ saved, c.p.ram a = r a
  same : ∀ a ∈ all, c.p.ram a = r a

/-- At his routine. -/
structure Steers (r : Ram) (c : Plan.Core) : Prop where
  here : Here 0xB0E9 0xF7 .top c
  stack : Has stackC c.p.ram
  saved : ∀ a ∈ saved, c.p.ram a = r a
  same : ∀ a ∈ cells, c.p.ram a = r a
  ticks : ∀ a ∈ ticks, c.p.ram a = lower (r a)

private theorem cell_clock : ∀ a ∈ cells, a < 0x800 ∧ inRanges clockRanges a = false := by
  have : (cells.all fun a => decide (a < 0x800) && !inRanges clockRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
theorem all_cell {a : UInt16} (h : a ∈ cells) : a ∈ all := List.mem_append_left _ h
theorem all_tick {a : UInt16} (h : a ∈ ticks) : a ∈ all := List.mem_append_right _ h
private theorem stack_plain : plain ((0x0E, .set [8]) :: stackC) = true := by native_decide
private theorem body_plain : plain bodyC = true := by native_decide

section
attribute [local irreducible] late cells all ticks

/-- From the pause test. -/
theorem from_gate {c : Plan.Core} (f : late.Fit (gateBox stSteer) c) :
    Thru late.spec V c fun c' => Halted c.p.ram c' ∨ Steers c.p.ram c' := by
  refine (Area.trip late_limits (Area.routine late_loader) steerJs _ _ _ _ steer_head (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by
      rcases List.mem_cons.1 hj with rfl | hj
      · exact True.intro
      · rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a b m e s t =>
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    have h2 : y = x := h2
    subst h2
    rcases Trip.gate t with t | ⟨_, _, _, _, t⟩
    · exact .inl ⟨a, b, m, e, s, (h1.trans t).1⟩
    · cases t.1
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
    have st : ∀ a ∈ all, p a = c.p.ram a := (h1.trans h3).1
    have t : ∀ a ∈ all, c'.p.ram a = q a := t.2.1
    refine .inr ⟨h, fun d hd => k.unsort stack_plain d (List.mem_cons_of_mem _ hd), s, fun a ha => ?_, fun a ha => ?_⟩
    · have := cell_clock a ha
      exact (t a (all_cell ha)).trans ((d.same a this.1 this.2).trans (st a (all_cell ha)))
    · rw [t a (all_tick ha), d.ticks a ha, st a (all_tick ha)]

private theorem st_all : ∀ d ∈ stSteer, d.1 ∈ all := by
  have : (stSteer.all fun d => all.contains d.1) = true := by native_decide
  intro d hd; simpa using List.all_eq_true.1 this d hd

/-- **From the start of a frame to his routine**, or a paused frame. -/
theorem to_routine {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (st : Has stSteer c.p.ram) : Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ Steers c.p.ram c' := by
  refine (late.start steer_start h hf h2 m).bind fun c1 R => ?_
  have f1 : late.Fit (startBox []) c1 := by
    refine ⟨R.here.code, R.here.nmiOff, ⟨R.here.pc, R.here.sp, rfl, rfl, rfl, flags_mem _ R.flags, R.here.i, R.here.bad, fun d hd => ?_, R.mem.glob, fun _ _ => rfl⟩, R.mem⟩
    simp only [startBox, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, R.empty]
    · simp [VS.mem, R.first]
  refine (Thru.drop (Area.trip (js := []) late_limits (Area.routine late_loader) _ _ _ _ steer_gate (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f1 trivial)).bind fun c2 T => ?_
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit l e box same t =>
    obtain rfl := Option.some.inj e
    obtain ⟨y, hy, f2⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    have w2 : ∀ a ∈ all, c2.p.ram a = c.p.ram a := fun a ha => (t.2.1 a ha).trans (R.same a (List.mem_append_right _ ha))
    have s2 : ∀ a ∈ saved, c2.p.ram a = c.p.ram a := fun a ha => (same a ha).trans (R.same a (List.mem_append_left _ ha))
    have f3 : late.Fit (gateBox stSteer) c2 := by
      refine ⟨f2.code, f2.ctrl, { f2.hold with cells := fun d hd => ?_ }, f2.mem⟩
      rcases List.mem_append.1 (mem_sorted hd) with hd | hd
      · exact f2.hold.cells d (show d ∈ sorted _ from (rfl : sorted ([(0x340, .set [0]), (0x773, .set [0])] ++ []) = _) ▸ hd)
      · rw [w2 _ (st_all d hd)]; exact st d hd
    refine (Thru.drop (from_gate f3)).mono fun c3 => ?_
    rintro (k | k)
    · exact .inl { k with saved := fun a ha => (k.saved a ha).trans (s2 a ha), same := fun a ha => (k.same a ha).trans (w2 a ha) }
    · exact .inr { k with
        saved := fun a ha => (k.saved a ha).trans (s2 a ha), same := fun a ha => (k.same a ha).trans (w2 a (all_cell ha))
        ticks := fun a ha => by rw [k.ticks a ha, w2 a (all_tick ha)] }

/-- **Behind his collision**: to the enemies, with everything of `all` as it was. -/
theorem from_collision {c : Plan.Core} (h : Here 0xB15D 0xF7 .top c) (k : Has backC c.p.ram) :
    Thru late.spec V c fun c' => Here 0xAEF6 0xF9 .top c' ∧ Has bodyC c'.p.ram ∧ (∀ a ∈ all, c'.p.ram a = c.p.ram a) ∧ ∀ a ∈ saved, c'.p.ram a = c.p.ram a :=
  (way steer_back h k).mono fun _ ⟨h, b, s, t⟩ => ⟨h, b.unsort body_plain, s, t⟩
end

/-! ## The movement, bound to it -/

private theorem stack_move : ∀ d ∈ stackC, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide

/-- **The movement**, `Thru.move`, in the area: at `$B15A` with the memory's condition and the stack. -/
theorem the_move {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec V c fun c' => Here 0xB15A 0xF7 .top c' ∧ Has stackC c'.p.ram ∧ AgreeM c'.p.ram (moveRam c.p.ram) ∧
      ∀ a, a < 0x800 → inRanges moveRanges a = false → c'.p.ram a = c.p.ram a := by
  have fr : FrameOk 0xF7 c.p.ram := by
    have val {a : UInt16} {u : UInt8} (h' : (a, VS.set [u]) ∈ stackC) : c.p.ram a = u := by simpa [VS.mem] using k _ h'
    intro e he
    have he : e ∈ ([(0x1F8, 0xF5), (0x1F9, 0xAE), (0x1FA, 0x77), (0x1FB, 0x81)] : List (UInt16 × UInt8)) := he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact val (by simp [stackC, moveStack])
  refine (Area.moveAt steer_move (P := Steady c.p.ram) (f := moveRam) h.here h.flags (by rw [e]; decide) (fun d hd => absurd hd List.not_mem_nil) h.mem
    fun ks still inv w => ?_).mono ?_
  · exact Thru.move w.walks w.state (watch_spec late) still (h.mem.quiet late_limits) ⟨h.here, fun _ _ => rfl, inv, fr⟩
  · rintro c' ⟨q, _, st⟩
    exact ⟨⟨q.here, q.flags, q.mem, rfl⟩, k.same fun d hd => q.same _ (stack_move d hd).1 (stack_move d hd).2, st w, q.same⟩

#print axioms to_routine
#print axioms the_move
#print axioms from_collision
end Smb.Level.Surface.Steer
