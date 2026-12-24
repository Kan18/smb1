import Smb.Level.Pipe.BlankKit

/-! # `Smb.Level.Play.Area.Checks` for `blank`: shrinkAnim, shrinkSize, hurt -/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem blank_shrinkAnim : blankKit.head (stShrink due4) (lastAnim blankKit.downs) waiting (blankKit.runs blankKit.tickJ blankKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem blank_shrinkSize : blankKit.head (stShrink ago4) (lastSize blankKit.downs) waiting (blankKit.runs blankKit.tickJ blankKit.sizeJ []) := ⟨headHints, by native_decide⟩
theorem blank_hurt : blankKit.head stHurt (lastStill blankKit.downs) waiting (blankKit.runs blankKit.tickJ blankKit.moveJ []) := ⟨headHints, by native_decide⟩

end Smb.Level.Pipe
