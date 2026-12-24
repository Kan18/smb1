import Smb.Level.Surface.SightDraw

/-! # The second half of a frame of normal control in `near`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_sightRel : near.puts relCells = true := by native_decide
theorem near_sightKeeps : near.loadKeeps seeAll = true := by native_decide
theorem near_sightTail : ∃ h, near.tripOk h none none (withMore [0x755] (lockEnds (foes [0x70B] []))) (cuts2 (nearKit.sightTail near_sightRel near_sightDraw near_sightKeeps)) (lastBack nearKit.downs) [] = true :=
  ⟨tailHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
