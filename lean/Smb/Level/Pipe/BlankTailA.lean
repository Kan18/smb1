import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: tAnim, tSize -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_tAnim : blankKit.tail (lastAnim blankKit.downs) (foes [0x70B, 0x70D] small) blankKit.tailAnim := ⟨tailHints, by native_decide⟩
theorem blank_tSize : blankKit.tail (lastSize blankKit.downs) (foes [0x70B, 0x70D] small) blankKit.tailSize := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
