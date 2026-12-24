import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.BedStations
import Smb.Level.Surface.BedHeights

/-! # `Area.Alt` for `cellLast`: from normal control to the enemies, with his height given -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cellLast_head : cellLastKit.head st8 (lastBack cellLastKit.downs) poised (cellLastKit.runsAlt heights) := ⟨nearHints ++ bedHints ++ Map.calmHints, by native_decide⟩

end Smb.Level.Surface.Bed
