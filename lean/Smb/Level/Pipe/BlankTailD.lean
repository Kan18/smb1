import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: tDies -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_tDies : blankKit.tail lastDies dead blankKit.tailDies := ⟨tailHints, by native_decide⟩

end Smb.Level.Pipe
