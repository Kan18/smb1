import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: tAnim, tSize -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_tAnim : capKit.tail (lastAnim capKit.downs) (foes [0x70B, 0x70D] small) capKit.tailAnim := ⟨tailHints, by native_decide⟩
theorem cap_tSize : capKit.tail (lastSize capKit.downs) (foes [0x70B, 0x70D] small) capKit.tailSize := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
