import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: tStill, tBack -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_tStill : capKit.tail (lastStill capKit.downs) (foes [0x70B] small) capKit.tailStill := ⟨tailHints, by native_decide⟩
theorem cap_tBack : capKit.tail (lastBack capKit.downs) (foes [0x70B] []) capKit.tailBack := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
