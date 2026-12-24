import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: tStill, tBack -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_tStill : blankKit.tail (lastStill blankKit.downs) (foes [0x70B] small) blankKit.tailStill := ⟨tailHints, by native_decide⟩
theorem blank_tBack : blankKit.tail (lastBack blankKit.downs) (foes [0x70B] []) blankKit.tailBack := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
