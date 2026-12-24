import Smb.Level.Surface.HangTail
import Smb.Level.Surface.StandEnd
import Smb.Level.Surface.CastleSlidingFrame

/-!
# The second half of the frame of a grab, at any height

`high_run`: at `$08` to `$A1` at the enemies. The check is that of the slide (`last_slidTail`). `sky_run`: rows 0 to 7 of the columns 196 to 204 stay, at any height (`sky_tail`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play
open Map (Known)

variable {r e : Ram}


attribute [local irreducible] late last slidMap highRows way loaderCells in
/-- **From the enemies to the end of the frame**, at `$08` to `$A1`. -/
theorem high_run {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (k : ∀ y ∈ lastSlid, Surface.Has y.cells c.p.ram) (w : World c.p.ram) (d : 0x30 ≤ c.p.ram 0xD4 ∧ c.p.ram 0xD4 ≤ 0xAB) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ World c'.p.ram ∧ Flagged c.p.ram c'.p.ram ∧ ∀ i ∈ slidHis, i ≠ 0xD4 → i ≠ 0x0E → c'.p.ram i = c.p.ram i := by
  have f : ∃ y ∈ lastSlid, last.Fit y c := by
    refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
    have f := h.fit (k _ (List.mem_singleton.2 rfl))
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  obtain ⟨y, hy, f⟩ := f
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) slidEnd _ _ _ _ last_slidTail (.inl ⟨hy, rfl⟩) f (slid_needs w d)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t =>
    obtain ⟨a1, a2, a3, _⟩ := slid_keeps w t
    exact ⟨a.pc, a1, a2, a3⟩
  | fit l e => cases e

def skyEnd : List (Station last) := [(.must, countJ, skyTail)]
theorem sky_loads : ∀ a ∈ skyAt, a < 0x800 ∧ inRanges loadRanges a = false := by
  have : (skyAt.all fun a => decide (a < 0x800) && !inRanges loadRanges a) = true := by native_decide
  intro a ha; simpa using List.all_eq_true.1 this a ha

attribute [local irreducible] late last skyAt loaderCells hangFoes in
/-- **The upper rows stay**, at any height. -/
theorem sky_run {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (k : Surface.Has hangFoes c.p.ram) (g : Counting c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ ∀ a ∈ skyAt, c'.p.ram a = c.p.ram a := by
  have f : last.Fit hangBox c := by
    have f := h.fit k
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  have sky {a : UInt16} (h : a ∈ skyAt) : a ∈ skyTail.held := List.mem_append_left _ h
  have need : Needs2 skyTail skyEnd c.p.ram := by
    refine ⟨fun e => (by cases e), fun a s1 => ⟨?_, fun _ _ => trivial⟩⟩
    exact g.keep (fun i hi => s1.1 i (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi)))) (s1.1 _ (List.mem_append_right _ List.mem_cons_self))
      (s1.1 _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) skyEnd _ _ _ _ sky_tail (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f need).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t =>
    refine ⟨a.pc, fun i hi => ?_⟩
    obtain ⟨u, v, s1, j, t⟩ := Trip.must t
    have j : MapStep u v := j
    exact (t.2.1 i (sky hi)).trans ((j.same i (sky_loads i hi).1 (sky_loads i hi).2).trans (s1.1 i (sky hi)))
  | fit l e => cases e

#print axioms high_run
#print axioms sky_run
end Smb.Level.Surface.Home
