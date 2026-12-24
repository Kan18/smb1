import Smb.Level.Surface.SightDraw

/-! # The second half of a frame of normal control in `walk`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_sightRel : walk.puts relCells = true := by native_decide
theorem walk_sightKeeps : walk.loadKeeps seeAll = true := by native_decide
theorem walk_sightTail : ∃ h, walk.tripOk h none none (withMore [0x755] (lockEnds (foes [0x70B] []))) (cuts2 (walkKit.sightTail walk_sightRel walk_sightDraw walk_sightKeeps)) (lastBack walkKit.downs) [] = true :=
  ⟨tailHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
