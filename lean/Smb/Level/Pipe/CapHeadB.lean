import Smb.Level.Pipe.CapKit

/-! # `Smb.Level.Play.Area.Checks` for `cap`: shrinkAnim, shrinkSize, hurt -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem cap_shrinkAnim : capKit.head (stShrink due4) (lastAnim capKit.downs) waiting (capKit.runs capKit.tickJ capKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem cap_shrinkSize : capKit.head (stShrink ago4) (lastSize capKit.downs) waiting (capKit.runs capKit.tickJ capKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem cap_hurt : capKit.head stHurt (lastStill capKit.downs) waiting (capKit.runs capKit.tickJ capKit.moveJ []) := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
