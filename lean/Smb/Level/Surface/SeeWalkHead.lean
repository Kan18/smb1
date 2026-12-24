import Smb.Level.Play.SeeKit
import Smb.Level.Surface.WalkKit

/-! # The first half of a frame of small Mario in `walk`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_seeCool : walk.casesOk stillHints 0x8100 0x8119 0xFC clockRanges stillCases = true := by native_decide
theorem walk_seeHole : walk.puts holeCells = true := by native_decide
theorem walk_seeStart : walk.startOk seeWatch = true := by native_decide
theorem walk_seeGate : ∃ h, walk.gateOk h seeWatch = true := ⟨headHints, by native_decide⟩
theorem walk_seeHead : ∃ h, walk.tripOk h (some (0xAEF6, lastSee walkKit.downs)) none seeWait (cuts2 (walkKit.seeHead walk_seeCool walk_seeHole)) [gateBox stOpen] [] = true :=
  ⟨headHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
