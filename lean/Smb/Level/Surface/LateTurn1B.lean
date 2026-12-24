import Smb.Level.Surface.LateKit

/-! # Slot 1's turn, a live goomba beside an empty slot or the star flag -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem run1_live_off : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0 ++ placeOf 1) [tailCase (turnC 1) (liveC 1 ++ offC 0) [offC 1 ++ offC 0, liveC 1 ++ offC 0, deadC 1 ++ offC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem run1_live_flag : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0 ++ placeOf 1) [tailCase (turnC 1) (liveC 1 ++ flagC 0) [offC 1 ++ flagC 0, liveC 1 ++ flagC 0, deadC 1 ++ flagC 0]]) = true := by native_decide

#print axioms run1_live_off
#print axioms run1_live_flag

end Smb.Level.Surface
