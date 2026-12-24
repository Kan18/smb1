import Smb.Level.Surface.WalkKit

/-! # `Smb.Level.Play.Area.Checks` for `walk`: shrinkAnim, shrinkSize, hurt -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_shrinkAnim : walkKit.head (stShrink due4) (lastAnim walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem walk_shrinkSize : walkKit.head (stShrink ago4) (lastSize walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem walk_hurt : walkKit.head stHurt (lastStill walkKit.downs) waiting (walkKit.runs walkKit.tickJ walkKit.moveJ []) := ⟨headHints, by native_decide⟩

end Smb.Level.Surface
