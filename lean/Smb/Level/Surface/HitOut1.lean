import Smb.Level.Surface.HitDead1

/-!
# Slot 1 when he is out of control, slot 0 live
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem out_dead1_live : dead1 outC .live = true := by native_decide
theorem out_live1_live : outLive1 (turnR [0, 1] ++ meetR ++ allR) .live = true := by native_decide

end Smb.Level.Surface.Hits
