import Smb.Level.Pipe.SizeKit
import Smb.Level.Surface.NearKit

/-! # The first half of a frame of small Mario in `near`, with his size held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_sizeStart : near.startOk sizeCells = true := by native_decide
theorem near_sizeGate : ∃ h, near.gateOk h sizeCells = true := ⟨nearHints, by native_decide⟩
theorem near_sizeHead : ∃ h, near.tripOk h (some (0xAEF6, lastOpen nearKit.downs)) none (sizeHolds waiting) (cuts2 nearKit.sizeHead) [gateBox stOpen] [] = true :=
  ⟨nearHints, by native_decide⟩

end Smb.Level.Surface
