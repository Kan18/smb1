import Smb.Level.Surface.UnitNineA
import Smb.Level.Surface.LateStep

/-! # `$09` from the enemies to the end of the frame, from the check in `UnitNineA` -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

attribute [local irreducible] late last in
theorem nine_kept {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (e : c.p.ram 0x0E = 8) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ c'.p.ram 0x09 = c.p.ram 0x09 := by
  have k : Has nineC c.p.ram := fun d hd => by
    rcases List.mem_append.1 (show d ∈ [(0x0E, VS.set [8])] ++ bodyC from hd) with hd | hd
    · rw [List.mem_singleton.1 hd]; simp [VS.mem, e]
    · exact b d hd
  have f : last.Fit { extEntry 0xAEF6 0xF9 with x := .top, cells := sorted nineC } c := by
    have f := h.fit k.sort
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (Area.trip last_limits (Area.routine last_loader) nineJs _ _ _ _ nine_ok (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) f
    (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t =>
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    exact ⟨a.pc, (t.2.1 _ (by simp [nineM])).trans ((h2.2 _ (by simp)).trans (h1.1 _ (by simp [nineM])))⟩
  | fit l e => cases e

#print axioms nine_kept
end Smb.Level.Surface.Steer
