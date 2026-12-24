import Smb.Level.Surface.UnitPipeB

/-! # The enemies' half while he goes into a pipe or falls into a hole: slot 1 live -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem pipe_live1 : [Cls.off, .flag, .dead].all (pipeLive1 (turnR [0, 1] ++ meetR)) = true := by native_decide
theorem pipe_live1_live : pipeLive1 (turnR [0, 1] ++ meetR ++ allR) .live = true := by native_decide

end Smb.Level.Surface.Steer
