import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: tOpen -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_tOpen : walkKit.tail (lastOpen walkKit.downs) (openMode) walkKit.tailOpen := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
