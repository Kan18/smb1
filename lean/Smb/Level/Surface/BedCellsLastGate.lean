import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.BedStations

/-! # `Area.Alt` for `cellLast`: the start and the gate -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cellLast_gate : ∃ h, cellLast.gateOk h poisedCells = true := ⟨nearHints, by native_decide⟩
theorem cellLast_start : cellLast.startOk poisedCells = true := by native_decide

end Smb.Level.Surface.Bed
