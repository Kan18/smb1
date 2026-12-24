import Smb.Level.Surface.HitWays
import Smb.Level.Surface.LateOwnDead0

/-!
# A defeated goomba's turn in slot 0; and slot 0 when he is out of control
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def dead0 (l : Cells) : Bool := stepOk (turnR [0] ++ bitsR) 0 0xAF05 0xAF08 0xF9 (bodyStack ++ looks ++ wholeOf 1) (l ++ deadC 0) [offC 0, deadC 0]
theorem ctrl_dead0 : ([0, 1, 2] : List (Fin 3)).all (fun b => dead0 (ctrlC ++ [(Foe.high 0, highs b)])) = true := by native_decide
theorem out_dead0 : dead0 outC = true := by native_decide
theorem out_live0 : stepOk (turnR [0]) 0 0xC8E0 0xC8FA 0xF7 (turnStack ++ placeOf 0 ++ looks ++ wholeOf 1) (outC ++ liveC 0) [offC 0, liveC 0, deadC 0] = true := by
  native_decide

end Smb.Level.Surface.Hits
