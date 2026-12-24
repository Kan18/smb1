import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: tDies -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_tDies : walkKit.tail lastDies dead walkKit.tailDies := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
