import Smb.Level.Surface.ArcKeep
import Smb.Level.Surface.OpenKeep

/-! # `Follows` for the cells of `Hills` and of `Cleared` together -/
namespace Smb.Level.Surface.Arcs
open Smb.Level.Surface.Steer
def wideCells : List UInt16 := hillCells ++ openRows
theorem wide_start : startL wideCells = true := by native_decide
theorem wide_gate : gateL wideCells = true := by native_decide
theorem wide_routine : routineL wideCells = true := by native_decide
theorem wide_out : outL wideCells = true := by native_decide
theorem wide_follows : Follows wideCells := ⟨wide_start, wide_gate, wide_routine, wide_out⟩
end Smb.Level.Surface.Arcs
