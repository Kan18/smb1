import Smb.Level.Surface.BedKits
import Smb.Level.Surface.BedStations

/-! # `Area.Alt` for `bedNear`: the start and the gate -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedNear_gate : ∃ h, bedNear.gateOk h poisedCells = true := ⟨nearHints, by native_decide⟩
theorem bedNear_start : bedNear.startOk poisedCells = true := by native_decide

end Smb.Level.Surface.Bed
