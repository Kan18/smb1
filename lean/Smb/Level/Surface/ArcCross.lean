import Smb.Level.Surface.ArcKeep
import Smb.Level.Surface.ArcHills
import Smb.Level.Surface.RoverStep
import Smb.Level.Surface.SkyRun

/-!
# From the start of a frame to the collision: `Strides`, the cells of `Hills`, and his offscreen bits

`hill_stride`: `stride_with` with `Unseen` at the same visit of `$B15A`.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Model.Play
open Smb.Level.Surface.Steer Smb.Level.Fall

/-- The premise holds at the collision too. -/
theorem HillsBy.moved {r q : Ram} (h : Hills r) (e : ∀ a ∈ hillCells, q a = r a) (n1 : placeR r ≤ placeR q + 640) (n2 : placeR q ≤ placeR r + 640) : HillsBy 19712 q := by
  have k {i c : Nat} (hq : i < 8) (c1 : 179 ≤ c) (c2 : c ≤ 196) : q (cell i c) = r (cell i c) := e _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hq, List.mem_map.2 ⟨c - 179, List.mem_range.2 (by omega), by rw [show 179 + (c - 179) = c by omega]⟩⟩)
  exact ⟨fun q hq c c1 c2 a b => (k (by omega) c1 c2).trans (h.over q hq c c1 c2 (by omega) (by omega)), fun q hq c c1 c2 a b => (k hq (by omega) c2).trans (h.behind q hq c c1 c2 (by omega) (by omega)),
    fun q hq a b => by rw [k hq (by decide) (by decide)]; exact h.last q hq (by omega) (by omega)⟩

private theorem stack_move : ∀ d ∈ stackC, d.1 < 0x800 ∧ inRanges moveRanges d.1 = false := by decide
private theorem foe_kept : ∀ i ∈ allKept.held, i ∈ Steer.foes := by
  have : (allKept.held.all fun i => Steer.foes.contains i) = true := by native_decide
  intro i hi; simpa using List.all_eq_true.1 this i hi
private theorem kept_out : ∀ i ∈ allKept.held, i < 0x800 ∧ inRanges moveRanges i = false := by
  have : (allKept.held.all fun a => decide (a < 0x800) && !inRanges moveRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha
private theorem saved_out : ∀ a ∈ saved, a < 0x800 ∧ inRanges moveRanges a = false := by decide

/-- `boxes` and `behind` in one. -/
theorem boxes_off {c : Plan.Core} (h : Here 0xB0E9 0xF7 .top c) (k : Has stackC c.p.ram) (e : c.p.ram 0x0E = 8) (w : Steady c.p.ram) :
    Thru late.spec V c fun d => ((Here 0xB15A 0xF7 .top d ∧ Has stackC d.p.ram ∧ Steer.Moved c.p.ram d.p.ram) ∧ Boxed d.p.ram) ∧ Unseen d.p.ram := by
  refine ((((move_first h k e w).both (box_first h k e w) List.mem_cons_self (fun _ q => q.1.here.pc) (fun _ q => q.1)).both (off_first h k e w) List.mem_cons_self
    (fun _ q => q.1.1.here.pc) (fun _ q => q.1)).mono_avoid fun _ ha => List.mem_cons_of_mem _ ha).mono ?_
  rintro c' ⟨⟨⟨q, ag⟩, _, b⟩, _, u⟩
  exact ⟨⟨⟨⟨q.here, q.flags, q.mem, rfl⟩, k.same fun d hd => q.same _ (stack_move d hd).1 (stack_move d hd).2, ag, q.same⟩, b⟩, u⟩

/-- **From the start of a frame to the collision**, or a paused frame. -/
theorem hill_stride {c : Plan.Core} (h : At 0x808F 0xFC c) (hf : c.p.regs.p &&& 0x3C = 0x24) (h2 : c.p.ram 0x340 = 0 ∨ c.p.ram 0x773 = 6)
    (m : late.Mem c.p.ram) (f : Fit7 c.p.ram) (e8 : c.p.ram 0x0E = 8) (z : c.p.ram 0x70B = 0) (z7 : c.p.ram 0x747 = 0) :
    Thru late.spec [] c fun c' => Halted c.p.ram c' ∨ ∃ s, Strides c.p.ram s c' ∧ (∀ a ∈ hillCells, c'.p.ram a = c.p.ram a) ∧ Unseen c'.p.ram := by
  refine (to_routine_with hill_follows h hf h2 m (steer_has e8 z z7)).bind fun c1 k => ?_
  rcases k with ⟨k, _, _⟩ | ⟨k, _, k9, kl⟩
  · exact Thru.here k.here.bad (k.mem.quiet late_limits) (.inl k)
  have sm : Same c.p.ram c1.p.ram := k.same
  have eng : c1.p.ram 0x0E = 8 := (sm _ (by decide)).trans e8
  have st := steer_has eng ((sm _ (by decide)).trans z) ((sm _ (by decide)).trans z7)
  refine (Thru.drop (boxes_off k.here k.stack eng (f.steady m sm z))).mono fun c2 ⟨⟨⟨h', k2, m2⟩, bx⟩, un⟩ => .inr ⟨c1.p.ram, ?_, fun a ha => ?_, un⟩
  · exact {
      here := h', stack := k2, steered := ⟨sm, k.ticks⟩, moved := m2, box := bx
      steer := st.same fun d hd => by
        simp only [stSteer, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> exact m2.same _ (by decide) (by decide)
      base := fun i hi => (m2.same i (saved_out i hi).1 (saved_out i hi).2).trans (k.saved i hi)
      held := fun i hi => (m2.same i (kept_out i hi).1 (kept_out i hi).2).trans (sm i (foe_cell (foe_kept i hi)))
      falls := by
        have g : Fall.Falls (moveRam c1.p.ram) := by
          rw [Stride.moveRam_eq]
          exact move_falls' (sm.dry (mem_dry m).1) (f.falls sm) (by rw [eng]; decide)
        exact g.congr fun i hi => m2.agree i (by revert i; decide)
      turn := (m2.same _ (by decide) (by decide)).trans k9
      free := (m2.same _ (by decide) (by decide)).trans ((sm _ (by decide)).trans z7) }
  · have o := hill_follows.clear a ha
    exact (m2.same a o.1 o.2.2.1).trans (kl a ha)

#print axioms hill_stride
end Smb.Level.Surface.Arcs
