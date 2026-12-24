import Smb.Level.Play.SmallKit
import Smb.Level.Surface.WalkKit

/-! # The first halves of the frames of an injury in `walk`, with `$756` held -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_smallLast : walkKit.head (stSmall (stLast 0xA 0xC9)) (lastOpen walkKit.downs) waiting (walkKit.frozen waking) := ⟨headHints, by native_decide⟩
theorem walk_smallAnim : walkKit.head (stSmall (stShrink due4)) (lastAnim walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.sizeJ [0x756]) := ⟨headHints, by native_decide⟩
theorem walk_smallSize : walkKit.head (stSmall (stShrink ago4)) (lastSize walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.sizeJ [0x756]) := ⟨headHints, by native_decide⟩
theorem walk_smallHurt : walkKit.head (stSmall stHurt) (lastStill walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.moveJ [0x756]) := ⟨headHints, by native_decide⟩

end Smb.Level.Surface
