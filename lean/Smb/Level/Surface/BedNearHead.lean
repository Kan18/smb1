import Smb.Level.Surface.BedKits
import Smb.Level.Surface.BedStations
import Smb.Level.Surface.BedHeights

/-! # `Area.Alt` for `bedNear`: from normal control to the enemies, with his height given -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedNear_head : bedNearKit.head st8 (lastBack bedNearKit.downs) poised (bedNearKit.runsAlt heights) := ⟨nearHints ++ bedHints, by native_decide⟩

end Smb.Level.Surface.Bed
