import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: tDies -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_tDies : capKit.tail lastDies dead capKit.tailDies := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
