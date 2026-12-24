import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: start, gate, low -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_first : walk.startOk allCells = true := by native_decide
theorem walk_gate : ∃ h, walk.gateOk h allCells = true := ⟨headHints, by native_decide⟩
theorem walk_low : (gAt walk.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Surface
