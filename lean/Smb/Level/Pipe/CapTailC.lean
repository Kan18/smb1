import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: tOpen -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_tOpen : capKit.tail (lastOpen capKit.downs) (openMode) capKit.tailOpen := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
