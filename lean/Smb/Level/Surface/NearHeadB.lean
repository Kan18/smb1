import Smb.Level.Surface.NearKit

/-! # `Smb.Level.Play.Area.Checks` for `near`: shrinkAnim, shrinkSize, hurt -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem near_shrinkAnim : nearKit.head (stShrink due4) (lastAnim nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.sizeJ []) := ⟨nearHints, by native_decide⟩
theorem near_shrinkSize : nearKit.head (stShrink ago4) (lastSize nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.sizeJ []) := ⟨nearHints, by native_decide⟩
theorem near_hurt : nearKit.head stHurt (lastStill nearKit.downs) waiting (nearKit.runs nearKit.tickJ nearKit.moveJ []) := ⟨nearHints, by native_decide⟩

end Smb.Level.Surface
