import Smb.Level.Pipe.SizeKit
import Smb.Level.Surface.WalkKit

/-! # The second half of a frame of small Mario in `walk`, with his size held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_sizeKeeps : walk.loadKeeps (0x753 :: 0x754 :: loadAll) = true := by native_decide
theorem walk_sizeTail : ∃ h, walk.tripOk h none none (sizeHolds openMode) (cuts2 (walkKit.sizeTail walk_sizeKeeps)) (lastOpen walkKit.downs) [] = true :=
  ⟨sizeHints, by native_decide⟩

end Smb.Level.Surface
