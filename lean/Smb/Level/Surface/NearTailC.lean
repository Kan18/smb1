import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: tOpen -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_tOpen : nearKit.tail (lastOpen nearKit.downs) (openMode) nearKit.tailOpen := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
