import Smb.Level.Surface.BedKits
import Smb.Level.Surface.BedStations

/-! # `Area.Alt` for `bedWalk`: the start and the gate -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedWalk_gate : ∃ h, bedWalk.gateOk h poisedCells = true := ⟨headHints, by native_decide⟩
theorem bedWalk_start : bedWalk.startOk poisedCells = true := by native_decide

end Smb.Level.Surface.Bed
