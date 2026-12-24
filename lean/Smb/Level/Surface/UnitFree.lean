import Smb.Level.Surface.UnitFreeA
import Smb.Level.Surface.LateStep

/-! # Who does not hold the pole at the enemies does not hold it at the end of the frame (`free_half`) -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem off_flag : offPiece 0xAF32 0xAF35 = true := by native_decide
def offJs : List (Station last) := [(.must, lastLoadJ, offM)]
def offEnd : Bool := last.tripOk (tailHints ++ slide) none none offM (cuts2 offJs) [offBox 0xAF35] []
theorem off_end : offEnd = true := by native_decide
theorem off_loads : (0x0E : UInt16) ∈ lastCells := by native_decide

/-- He does not hold the pole. -/
def Off (r : Ram) : Prop := offV.mem (r 0x0E) = true
theorem Off.ne {r : Ram} (h : Off r) : r 0x0E ≠ 4 ∧ r 0x0E ≠ 5 := by
  constructor <;> · intro e; unfold Off at h; rw [e] at h; revert h; decide
theorem Off.still {r r' : Ram} (h : Off r) (s : offM.Still r r') : Off r' :=
  (s.2 (0x0E, offV) (List.mem_singleton.2 rfl)).elim (fun e => by unfold Off; rw [e]; exact h) id

theorem off_fit {pc : UInt16} {c : Plan.Core} (f : last.Fit (plainBox pc) c) (o : Off c.p.ram) : last.Fit (offBox pc) c := by
  have k : ∀ d ∈ (0x0E, offV) :: bodyC, d.2.mem (c.p.ram d.1) = true := fun d hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact o
    · exact f.hold.cells d hd
  exact ⟨f.code, f.ctrl, { f.hold with cells := k }, f.mem⟩

theorem off_piece {pc e : UInt16} (hp : offPiece pc e = true) {c : Plan.Core} (f : last.Fit (plainBox pc) c) (o : Off c.p.ram) :
    Thru last.spec V c fun c' => last.Fit (plainBox e) c' ∧ Off c'.p.ram := by
  refine (Area.trip (js := []) last_limits (Area.routine last_loader) _ _ _ _ hp (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (off_fit f o) trivial).mono ?_
  intro c' T
  cases T with
  | done _ _ _ _ _ t => exact absurd t.1 (by simp)
  | fit b eq box same t =>
    obtain rfl := Option.some.inj eq
    obtain ⟨y, hy, f'⟩ := box
    obtain rfl := List.mem_singleton.1 hy
    exact ⟨f', o.still t.2⟩

attribute [local irreducible] late last in
/-- **From `$AEF6` to `$8178`**: if `$0E` is 3, 6 or 8 in front, it is not 4 or 5 behind. -/
theorem free_half {c : Plan.Core} (h : Here 0xAEF6 0xF9 .top c) (b : Has bodyC c.p.ram) (o : Off c.p.ram) :
    Thru late.spec V c fun c' => c'.p.regs.pc = 0x8178 ∧ Off c'.p.ram := by
  have f : last.Fit (plainBox 0xAEF6) c := by
    have f := h.fit b
    have m := f.mem.widen late_last
    exact ⟨f.code, f.ctrl, { f.hold with glob := m.glob }, m⟩
  rw [late_spec, ← last_spec]
  refine (off_piece off_foes f o).bind fun c1 ⟨f1, o1⟩ => (off_piece off_flag f1 o1).bind fun c2 ⟨f2, o2⟩ => ?_
  refine (Area.trip last_limits (Area.routine last_loader) offJs _ _ _ _ off_end (.inl ⟨List.mem_singleton.2 rfl, rfl⟩) (off_fit f2 o2)
    (Needs2.trivial (fun j hj r => by rw [List.mem_singleton.1 hj]; exact True.intro) _)).mono fun c' T => ?_
  cases T with
  | done a _ _ _ _ t =>
    obtain ⟨x, y, h1, h2, t⟩ := Trip.must t
    have q : Off y := by unfold Off; rw [h2.2 _ off_loads]; exact o2.still h1
    exact ⟨a.pc, q.still t.2⟩
  | fit l e => cases e

#print axioms free_half
end Smb.Level.Surface.Steer
