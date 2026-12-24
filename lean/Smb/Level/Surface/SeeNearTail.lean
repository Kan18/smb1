import Smb.Level.Play.SeeEnd
import Smb.Level.Surface.NearKit

/-! # The second half of a frame of small Mario in `near`, with `$755` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_seeRel : near.puts relCells = true := by native_decide
theorem near_seeSee : near.puts seeCells = true := by native_decide
theorem near_seeKeeps : near.loadKeeps seeAll = true := by native_decide
theorem near_seeTail : ∃ h, near.tripOk h none none (seeEnds [] openMode) (cuts2 (nearKit.seeTail near_seeRel near_seeSee near_seeKeeps)) (lastSee nearKit.downs) [] = true :=
  ⟨tailHints ++ "track 79e\n", by native_decide⟩

end Smb.Level.Surface
