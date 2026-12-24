import Smb.Level.Play.SmallKit
import Smb.Level.Surface.NearKit

/-! # The first halves of the frames of an injury in `near`, with `$756` held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_smallLast : nearKit.head (stSmall (stLast 0xA 0xC9)) (lastOpen nearKit.downs) waiting (nearKit.frozen waking) := ⟨nearHints, by native_decide⟩
theorem near_smallAnim : nearKit.head (stSmall (stShrink due4)) (lastAnim nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.sizeJ [0x756]) := ⟨nearHints, by native_decide⟩
theorem near_smallSize : nearKit.head (stSmall (stShrink ago4)) (lastSize nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.sizeJ [0x756]) := ⟨nearHints, by native_decide⟩
theorem near_smallHurt : nearKit.head (stSmall stHurt) (lastStill nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.moveJ [0x756]) := ⟨nearHints, by native_decide⟩

end Smb.Level.Surface
