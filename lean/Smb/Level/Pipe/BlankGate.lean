import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: start, gate, low -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_first : blank.startOk allCells = true := by native_decide
theorem blank_gate : ∃ h, blank.gateOk h allCells = true := ⟨headHints, by native_decide⟩
theorem blank_low : (gAt blank.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Pipe
