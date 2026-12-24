import Smb.Level.Surface.LateFrame

/-!
# The enemies at the first control on the surface

`Risen.late` and `Risen.herd`: the state on top of the exit pipe is in the area `late`, and the slots are as `Herd 0 0` says. With `late_frame`
this starts the count of the movements at 0.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room Smb.Bound Smb.Bound.Sweep

theorem arrival_late : areaMask Rise.arrival late.G late.rels late.world late.level = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.late {c : Plan.Core} (h : Risen c) : Entry late.Between c := h.fits.entry h.code h.aligned arrival_late

theorem arrival_slots : (liveC 0 ++ liveC 1 ++ offC 2 ++ offC 3 ++ offC 4 ++ offC 5 ++ stRoam).all
    (fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide

theorem _root_.Smb.Level.Room.Risen.herd {c : Plan.Core} (h : Risen c) : Herd 0 0 c.p.ram ∧ Has stRoam c.p.ram := by
  have k : Has (liveC 0 ++ liveC 1 ++ offC 2 ++ offC 3 ++ offC 4 ++ offC 5 ++ stRoam) c.p.ram :=
    fun d hd => VS.sub_sound (List.all_eq_true.1 arrival_slots d hd) (h.fits.glob d.1)
  have place (j : Foe) (l : Has (liveC j) c.p.ram) : Strolled 0 c.p.ram j := by
    have on : c.p.ram j.on = 1 := by simpa [VS.mem] using l (j.on, .set [1]) (by simp [liveC])
    have six : c.p.ram j.kind = 6 := by simpa [VS.mem] using l (j.kind, .set [6]) (by simp [liveC])
    have st : (VS.set [0, 1, 2, 3, 4]).mem (c.p.ram j.state) = true := l (j.state, _) (by simp [liveC])
    rcases h.foes.slot j with e | e | ⟨_, e⟩ | e
    · rw [on] at e; cases e
    · rw [six] at e; exact absurd e (by decide)
    · simp only [VS.mem, List.contains_eq_mem, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at st
      rcases st with s | s | s | s | s <;> rw [s] at e <;> exact absurd e (by decide)
    · exact e.place
  refine ⟨⟨.live k.left.left.left.left.left.left (place 0 k.left.left.left.left.left.left),
    .live k.left.left.left.left.left.right (place 1 k.left.left.left.left.left.right), fun j hj => .inl ?_, .inl k.left.right⟩, k.right⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact k.left.left.left.left.right
  · exact k.left.left.left.right
  · exact k.left.left.right

#print axioms Smb.Level.Room.Risen.late
#print axioms Smb.Level.Room.Risen.herd
end Smb.Level.Surface
