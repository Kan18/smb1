import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.MapHints

/-! # `Area.Alt` for `cellSoon`: the enemies, up to the end of the frame -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cellSoon_tail : cellSoonKit.tail (lastBack cellSoonKit.downs) (foes [0x70B] []) cellSoonKit.tailBack := ⟨tailHints ++ Map.markHints, by native_decide⟩

end Smb.Level.Surface.Bed
