import Smb.Level.Surface.LateOwn
import Smb.Level.Surface.LateOwnGrip1A

/-! # Slot 1 while he holds the pole, slot 0 not live -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

theorem grip_dead1 : [Cls.off, .flag, .dead].all gripDead1 = true := by native_decide
theorem grip_live1 : [Cls.off, .flag, .dead].all (gripLive1 (turnR [0, 1] ++ meetR)) = true := by native_decide

end Smb.Level.Surface
