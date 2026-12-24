import Smb.Level.Surface.BedKits
import Smb.Level.Surface.MapHints

/-! # `Area.Alt` for `bedWalk`: the enemies, up to the end of the frame -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedWalk_tail : bedWalkKit.tail (lastBack bedWalkKit.downs) (foes [0x70B] []) bedWalkKit.tailBack := ⟨tailHints ++ Map.markHints, by native_decide⟩

end Smb.Level.Surface.Bed
