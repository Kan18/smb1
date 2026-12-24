import Smb.Level.Pipe.SizeKit
import Smb.Level.Surface.WalkKit

/-! # The first half of a frame of small Mario in `walk`, with his size held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_sizeStart : walk.startOk sizeCells = true := by native_decide
theorem walk_sizeGate : ∃ h, walk.gateOk h sizeCells = true := ⟨headHints, by native_decide⟩
theorem walk_sizeHead : ∃ h, walk.tripOk h (some (0xAEF6, lastOpen walkKit.downs)) none (sizeHolds waiting) (cuts2 walkKit.sizeHead) [gateBox stOpen] [] = true :=
  ⟨headHints, by native_decide⟩

end Smb.Level.Surface
