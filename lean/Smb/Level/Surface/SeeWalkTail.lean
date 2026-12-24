import Smb.Level.Play.SeeEnd
import Smb.Level.Surface.WalkKit

/-! # The second half of a frame of small Mario in `walk`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_seeRel : walk.puts relCells = true := by native_decide
theorem walk_seeSee : walk.puts seeCells = true := by native_decide
theorem walk_seeKeeps : walk.loadKeeps seeAll = true := by native_decide
theorem walk_seeTail : ∃ h, walk.tripOk h none none (seeEnds [] openMode) (cuts2 (walkKit.seeTail walk_seeRel walk_seeSee walk_seeKeeps)) (lastSee walkKit.downs) [] = true :=
  ⟨tailHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
