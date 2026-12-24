import Smb.Level.Surface.MapHints

/-! # `Smb.Level.Play.Area.Checks` for `mapped`: tBack -/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem map_tBack : mapKit.tail (lastBack mapKit.downs) (foes [0x70B] []) mapKit.tailBack := ⟨tailHints ++ markHints, by native_decide⟩

end Smb.Level.Surface.Map
