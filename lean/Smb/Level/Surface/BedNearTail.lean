import Smb.Level.Surface.BedKits
import Smb.Level.Surface.MapHints

/-! # `Area.Alt` for `bedNear`: the enemies, up to the end of the frame -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem bedNear_tail : bedNearKit.tail (lastBack bedNearKit.downs) (foes [0x70B] []) bedNearKit.tailBack := ⟨tailHints ++ Map.markHints, by native_decide⟩

end Smb.Level.Surface.Bed
