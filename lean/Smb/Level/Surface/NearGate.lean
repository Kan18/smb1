import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: start, gate, low -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_first : near.startOk allCells = true := by native_decide
theorem near_gate : ∃ h, near.gateOk h allCells = true := ⟨nearHints, by native_decide⟩
theorem near_low : (gAt near.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide

end Smb.Level.Surface
