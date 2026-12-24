import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: start, gate, low -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_first : cap.startOk allCells = true := by native_decide
theorem cap_gate : ∃ h, cap.gateOk h allCells = true := ⟨headHints, by native_decide⟩
theorem cap_low : (gAt cap.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Pipe
