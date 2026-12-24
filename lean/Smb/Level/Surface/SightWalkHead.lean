import Smb.Level.Play.SightKit
import Smb.Level.Surface.WalkKit

/-! # The first half of a frame of normal control in `walk`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride
open Smb.Level.Room (lowerCases)

theorem walk_sightCool : walk.casesOk coolHints 0x8100 0x8119 0xFC clockRanges (lowerCases 0x785) = true := by native_decide
theorem walk_sightHole : walk.puts holeCells = true := by native_decide
theorem walk_sightStart : walk.startOk sightWatch = true := by native_decide
theorem walk_sightGate : ∃ h, walk.gateOk h sightWatch = true := ⟨headHints, by native_decide⟩
theorem walk_sightHead : ∃ h, walk.tripOk h (some (0xAEF6, lastBack walkKit.downs)) none sightWait (cuts2 (walkKit.sightHead walk_sightCool walk_sightHole)) [gateBox st8] [] = true :=
  ⟨headHints, by native_decide⟩

end Smb.Level.Surface
