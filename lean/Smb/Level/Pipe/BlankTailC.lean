import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: tOpen -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_tOpen : blankKit.tail (lastOpen blankKit.downs) (openMode) blankKit.tailOpen := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
