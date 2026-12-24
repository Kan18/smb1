import Smb.Level.Play.SmallKit
import Smb.Level.Surface.NearKit

/-! # The second half of a frame that hurts him, in `near` -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_smallTail : nearKit.tail (lastBack nearKit.downs) (foes [0x70B] []) nearKit.tailHurts := ⟨tailHints, by native_decide⟩

end Smb.Level.Surface
