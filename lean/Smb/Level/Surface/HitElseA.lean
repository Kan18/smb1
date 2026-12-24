import Smb.Level.Surface.HitTailOut
import Smb.Level.Surface.HitDead0
import Smb.Level.Surface.HitSix

/-!
# When he is in a pipe, on the pole or lost: the checks for slot 0, the sixth slot and the tail

`$0E` is 3, 4, 5 or 6. The enemies' collision with him leaves at once then. A hammer does not ask for `$0E`, so behind the misc objects he may be out of control.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def elseV : VS := .set [3, 4, 5, 6]
def elseC : Cells := [(0x0E, elseV)]
theorem else_dead0 : dead0 elseC = true := by native_decide
theorem else_live0 : stepOk (turnR [0]) 0 0xC8E0 0xC8FA 0xF7 (turnStack ++ placeOf 0 ++ looks ++ wholeOf 1) (elseC ++ liveC 0) [offC 0, liveC 0, deadC 0] = true := by
  native_decide
theorem else_six : stepOk (turnR [5]) 5 0xAF05 0xAF08 0xF9 sixKept (elseC ++ itemC 0x2E) [offC 5, itemC 0x2E] = true := by
  native_decide
set_option maxRecDepth 100000 in
theorem else_misc : softs.all (fun l => miscOk (tailSoft l) l elseC) = true := by native_decide
/-- On the pole `$0E` can go from 4 to 5 here. -/
theorem else_flag : Surface.pieceOk lightR 0xAF32 0xAF35 .top .top allKept.held (bodyC ++ elseC) (bodyC ++ elseC) = true := by native_decide
theorem else_timer : pieceOk 0xAF35 0xAF38 .top (bodyC ++ elseC) bodyC = true := by native_decide

end Smb.Level.Surface.Hits
