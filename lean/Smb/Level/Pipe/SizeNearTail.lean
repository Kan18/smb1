import Smb.Level.Pipe.SizeKit
import Smb.Level.Surface.NearKit

/-! # The second half of a frame of small Mario in `near`, with his size held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_sizeKeeps : near.loadKeeps (0x753 :: 0x754 :: loadAll) = true := by native_decide
theorem near_sizeTail : ∃ h, near.tripOk h none none (sizeHolds openMode) (cuts2 (nearKit.sizeTail near_sizeKeeps)) (lastOpen nearKit.downs) [] = true :=
  ⟨sizeHints, by native_decide⟩

end Smb.Level.Surface
