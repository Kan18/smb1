import Smb.Level.Surface.BedKits
import Smb.Level.Surface.BedStations
import Smb.Level.Surface.BedHeights

/-! # `Area.Alt` for `bedWalk`: from normal control to the enemies, with his height given -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedWalk_head : bedWalkKit.head st8 (lastBack bedWalkKit.downs) poised (bedWalkKit.runsAlt heights) := ⟨headHints ++ bedHints, by native_decide⟩

end Smb.Level.Surface.Bed
