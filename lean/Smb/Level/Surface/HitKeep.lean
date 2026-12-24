import Smb.Level.Surface.ArcKeep
import Smb.Level.Surface.FlatKeep

/-! # The rows 0 to 11 of the map that the hit's frame looks at stay up to the collision -/
namespace Smb.Level.Surface.Steer

/-- The rows 8 to 11, and what `Hills` speaks of. -/
def blowCells : List UInt16 := Falling.restRows ++ Arcs.hillCells
theorem map_start : startL blowCells = true := by native_decide
theorem map_gate : gateL blowCells = true := by native_decide
theorem map_routine : routineL blowCells = true := by native_decide
theorem map_out : outL blowCells = true := by native_decide
theorem map_follows : Follows blowCells := ⟨map_start, map_gate, map_routine, map_out⟩

end Smb.Level.Surface.Steer
