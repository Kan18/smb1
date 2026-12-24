import Smb.Level.Surface.GrabCut
import Smb.Level.Surface.CastleDown

/-!
# `FlagpoleRoutine` for anyone on the pole, or hurt
-/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-! `FlagpoleRoutine`, `$AF32` to `$AF35`: the slide is over if he is at `$A2` or below, or the flag at `$AA` or below. -/
def fromTo (a b : Nat) : VS := .set ((List.range (b + 1 - a)).map fun n => (a + n).toUInt8)
def onP : Cells := [(0x0E, .set [4]), (0x1D, .set [3])]
def goneV : VS := .set [0xA, 0xB]
def flagFam : List Family := [⟨Home.flagRanges, [
  ⟨onP ++ [(0xCE, fromTo 0xA2 0xFF)], [[(0x0E, .set [4, 5])]]⟩, ⟨onP ++ [(0xD4, fromTo 0xAA 0xFF)], [[(0x0E, .set [4, 5])]]⟩,
  ⟨onP ++ [(0xCE, fromTo 0 0xA1), (0xD4, fromTo 0 0xA9)], [[(0x0E, .set [4])]]⟩, ⟨[(0x0E, .set [4]), (0x1D, .set [0, 1, 2])], [[(0x0E, .set [4])]]⟩,
  ⟨[(0x0E, goneV)], [[(0x0E, goneV)]]⟩]⟩]
theorem flag_ok : last.familiesOk Home.flagHints .top 0xAF32 0xAF35 0xF9 flagFam = true := by native_decide
theorem flag_cover : (allBytes.all fun u => ((fromTo 0xA2 0xFF).mem u || (fromTo 0 0xA1).mem u) && ((fromTo 0xAA 0xFF).mem u || (fromTo 0 0xA9).mem u) &&
    (!(gAt last.G 0x1D).mem u || (VS.set [3]).mem u || (VS.set [0, 1, 2]).mem u) &&
    (!(VS.set [4, 0xA, 0xB]).mem u || (VS.set [4]).mem u || goneV.mem u)) = true := by native_decide
def flagJ : Joint last := stretchJoint last flag_ok Home.flagRanges [(0x0E, .set [4, 0xA, 0xB])] [[(0x0E, .set [4, 5])], [(0x0E, goneV)]]
  (by native_decide) (by decide) (fun _ => True) fun r m _ h => by
    have c u := List.all_eq_true.1 flag_cover u (Play.mem_allBytes u)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
    have h : (VS.set [4, 0xA, 0xB]).mem (r 0x0E) = true := h _ (List.mem_singleton.2 rfl)
    have s := (c (r 0x1D)).1.2
    rw [m.glob 0x1D] at s
    refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
    rcases (c (r 0x0E)).2 with (e | e) | e
    · rw [h] at e; cases e
    · rcases s with (s | s) | s
      · cases s
      · rcases (c (r 0xCE)).1.1.1 with x | x
        · exact ⟨_, .head _, hasCons e (hasCons s (hasCons x hasNil))⟩
        · rcases (c (r 0xD4)).1.1.2 with y | y
          · exact ⟨_, .tail _ (.head _), hasCons e (hasCons s (hasCons y hasNil))⟩
          · exact ⟨_, .tail _ (.tail _ (.head _)), hasCons e (hasCons s (hasCons x (hasCons y hasNil)))⟩
      · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), hasCons e (hasCons s hasNil)⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), hasCons e hasNil⟩

end Smb.Level.Surface.Grab
