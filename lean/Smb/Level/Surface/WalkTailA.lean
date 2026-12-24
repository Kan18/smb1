import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: tAnim, tSize -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_tAnim : walkKit.tail (lastAnim walkKit.downs) (foes [0x70B, 0x70D] small) walkKit.tailAnim := ⟨tailHints, by native_decide⟩
theorem walk_tSize : walkKit.tail (lastSize walkKit.downs) (foes [0x70B, 0x70D] small) walkKit.tailSize := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
