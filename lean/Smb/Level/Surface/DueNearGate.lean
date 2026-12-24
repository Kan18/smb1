import Smb.Level.Surface.DueArea

/-! # `Smb.Level.Play.Area.Due` for `dryNear`: the gate -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem dryNear_gate : ∃ h, dryNear.gateOk h allCells = true := ⟨nearHints, by native_decide⟩

end Smb.Level.Surface.Due
