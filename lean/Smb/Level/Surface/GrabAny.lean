import Smb.Level.Surface.GrabFrame
import Smb.Level.Surface.GrabHead8
import Smb.Level.Surface.GrabHead9
import Smb.Level.Surface.GrabHeadA
import Smb.Level.Surface.GrabTail
import Smb.Level.Surface.GrabRest
import Smb.Level.Surface.WideLeg

/-!
# The tick in which anyone takes the pole

`grab_any`: Mario of any size, anywhere in 1-1's surface, in normal control or interrupted, `$747` running or not. If `$0E` is 4 or 5 behind the tick, then `Grabbed`: he hangs at the pole's
column, `$1D` = 3, his speed is gone, the scroll lock went up by one, and page, height and size are those of the lookup that found the pole. `$0E` = 5 can happen at once, where he takes the pole
at `$A2` or below: `FlagpoleRoutine` runs behind the collision in the same frame (`Foot`). `OpenAt.grab` is the same from the class `Open`.
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Wide (Moded OpenAt)

theorem grab_plain : ∀ y ∈ grabEnd, y = tailAt 0xAEF6 y.cells := by
  intro y hy
  simp only [grabEnd, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> rfl

theorem grab_pick (s : Ram) (k : Knows grabEnd s) : ∃ t ∈ [freeT, gripT], Holding t.cells s := by
  obtain ⟨y, hy, k⟩ := k
  simp only [grabEnd, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact ⟨freeT, List.mem_cons_self, k⟩
  · exact ⟨gripT, List.mem_cons_of_mem _ List.mem_cons_self, k⟩

theorem grab_forks {vs : List UInt8} (h : headOk vs = true) : Forks last cellsG (stG vs) (0xAEF6, grabEnd) ground headJ [freeT, gripT] where
  start := grab_start
  gate := ⟨_, grab_gate⟩
  head := ⟨_, h⟩
  tails := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨_, tail_free⟩
    · exact ⟨_, tail_grip⟩
  plain := grab_plain
  pick := grab_pick
  within := rfl
  ext := Area.routine last_loader
  low := last_low

theorem grab_of {vs : List UInt8} (h : headOk vs = true) {c : Plan.Core} (he : Entry last.Between c) (m : (VS.set vs).mem (c.p.ram 0x0E) = true) (z : c.p.ram 0x746 = 0)
    (f : freeV.mem (c.p.ram 0x0E) = true) : Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry last.Between c' ∧
      (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 → Grabbed 5 6 c.p.ram c'.p.ram) := by
  have x := (grab_forks h).route he (hasCons m (hasCons (d := (0x746, .set [0])) (by simp [VS.mem, z]) hasNil)) (Needs2.trivial (fun j hj r => by
      simp only [headJ, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro) _) fun t ht s => Needs2.trivial (fun j hj r => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · simp only [freeT, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> exact True.intro
      · simp only [gripT, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl <;> exact True.intro) _
  rw [last_spec] at x
  refine ⟨x.1, fun n c' t => ?_⟩
  obtain ⟨n1, e⟩ := x.2 n c' t
  exact ⟨n1, { e with ram := e.ram.1 }, grabbed e.ram.2 f⟩

/-- **The tick in which anyone takes the pole.** -/
theorem grab_any {c : Plan.Core} (he : Entry last.Between c) (m : Moded c.p.ram) (z : c.p.ram 0x746 = 0) :
    Safe oneOne c ∧ ∀ n c', Tick oneOne c n c' → n = 1 ∧ Entry last.Between c' ∧ (c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5 → Grabbed 5 6 c.p.ram c'.p.ram) := by
  rcases m with e | e | e | e | e
  · exact grab_of head8 he (by rw [e]; rfl) z (by rw [e]; rfl)
  · exact grab_of head9 he (by rw [e]; rfl) z (by rw [e]; rfl)
  · exact grab_of headA he (by rw [e]; rfl) z (by rw [e]; rfl)
  · exact grab_of headA he (by rw [e]; rfl) z (by rw [e]; rfl)
  · exact grab_of head9 he (by rw [e]; rfl) z (by rw [e]; rfl)

theorem _root_.Smb.Level.Surface.Wide.OpenAt.grab {a L U q : Nat} {c : Plan.Core} (h : OpenAt a L U q c) {n : Nat} {c' : Plan.Core} (t : Tick oneOne c n c')
    (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : n = 1 ∧ Grabbed 5 6 c.p.ram c'.p.ram := by
  obtain ⟨n1, _, g⟩ := (grab_any h.entry h.mode h.untouched.task).2 n c' t
  exact ⟨n1, g on⟩

#print axioms grab_any
end Smb.Level.Surface.Grab
