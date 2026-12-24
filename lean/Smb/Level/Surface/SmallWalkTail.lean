import Smb.Level.Play.SmallKit
import Smb.Level.Surface.WalkKit

/-! # The second half of a frame that hurts him, in `walk` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_smallTail : walkKit.tail (lastBack walkKit.downs) (foes [0x70B] []) walkKit.tailHurts := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
