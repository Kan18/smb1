import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: tDies -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_tDies : nearKit.tail lastDies dead nearKit.tailDies := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
