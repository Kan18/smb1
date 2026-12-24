import Smb.Level.Surface.BedCellsKits
import Smb.Level.Surface.MapHints

/-! # `Area.Alt` for `cellWalk`: the enemies, up to the end of the frame -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cellWalk_tail : cellWalkKit.tail (lastBack cellWalkKit.downs) (foes [0x70B] []) cellWalkKit.tailBack := ⟨tailHints ++ Map.markHints, by native_decide⟩

end Smb.Level.Surface.Bed
