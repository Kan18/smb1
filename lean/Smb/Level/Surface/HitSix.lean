import Smb.Level.Surface.HitWays
import Smb.Level.Surface.LateOwnDead0

/-!
# A power-up in the sixth slot when he is out of control
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def sixKept : List UInt16 := bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5
theorem out_six : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 sixKept (outC ++ itemC 0x2E) [offC 5, itemC 0x2E] = true := by native_decide
end Smb.Level.Surface.Hits
