import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: tStill, tBack -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_tStill : nearKit.tail (lastStill nearKit.downs) (foes [0x70B] small) nearKit.tailStill := ⟨tailHints, by native_decide⟩
theorem near_tBack : nearKit.tail (lastBack nearKit.downs) (foes [0x70B] []) nearKit.tailBack := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
