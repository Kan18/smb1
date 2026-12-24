import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: tStill, tBack -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_tStill : walkKit.tail (lastStill walkKit.downs) (foes [0x70B] small) walkKit.tailStill := ⟨tailHints, by native_decide⟩
theorem walk_tBack : walkKit.tail (lastBack walkKit.downs) (foes [0x70B] []) walkKit.tailBack := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
