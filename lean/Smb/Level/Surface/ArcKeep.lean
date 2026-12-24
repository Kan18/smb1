import Smb.Level.Surface.FootKeep
import Smb.Level.Surface.ArcCells

/-! # `Follows` for the cells of `Hills` -/
namespace Smb.Level.Surface.Arcs
open Smb.Level.Surface.Steer

/-- Rows 0 to 7 of the columns 179 to 196. -/
def hillCells : List UInt16 := (List.range 8).flatMap fun q => (List.range 18).map fun k => cell q (179 + k)

theorem hill_start : startL hillCells = true := by native_decide
theorem hill_gate : gateL hillCells = true := by native_decide
theorem hill_routine : routineL hillCells = true := by native_decide
theorem hill_out : outL hillCells = true := by native_decide
theorem hill_follows : Follows hillCells := ⟨hill_start, hill_gate, hill_routine, hill_out⟩

end Smb.Level.Surface.Arcs
