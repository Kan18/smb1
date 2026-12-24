import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryWalk`: the gate -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryWalk_gate : ∃ h, dryWalk.gateOk h allCells = true := ⟨headHints, by native_decide⟩

end Smb.Level.Surface.Due
