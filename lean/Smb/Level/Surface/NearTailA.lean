import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: tAnim, tSize -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_tAnim : nearKit.tail (lastAnim nearKit.downs) (foes [0x70B, 0x70D] small) nearKit.tailAnim := ⟨tailHints, by native_decide⟩
theorem near_tSize : nearKit.tail (lastSize nearKit.downs) (foes [0x70B, 0x70D] small) nearKit.tailSize := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
