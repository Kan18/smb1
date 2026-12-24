import Smb.Level.Surface.HitDead1

/-!
# A defeated goomba's turn in slot 1, a third of the cases
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem ctrl_dead1_0 : Cls.all.all (fun q => dead1 (ctrlC ++ [(Foe.high 1, highs 0)]) q) = true := by native_decide

end Smb.Level.Surface.Hits
