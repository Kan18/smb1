import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.BedStations

/-! # `Area.Alt` for `cellWalk`: the start and the gate -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cellWalk_gate : ∃ h, cellWalk.gateOk h poisedCells = true := ⟨headHints, by native_decide⟩
theorem cellWalk_start : cellWalk.startOk poisedCells = true := by native_decide

end Smb.Level.Surface.Bed
