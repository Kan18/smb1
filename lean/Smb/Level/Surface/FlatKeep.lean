import Smb.Level.Surface.FootKeep
import Smb.Level.Surface.RiseHead

/-! # `Follows` for rows 8 to 11 in full: what `rise_run` reads of the map -/
namespace Smb.Level.Surface.Steer
open Smb.Level.Surface.Falling (restRows)

theorem rest_start : startL restRows = true := by native_decide
theorem rest_gate : gateL restRows = true := by native_decide
theorem rest_routine : routineL restRows = true := by native_decide
theorem rest_out : outL restRows = true := by native_decide
theorem rest_follows : Follows restRows := ⟨rest_start, rest_gate, rest_routine, rest_out⟩

end Smb.Level.Surface.Steer
