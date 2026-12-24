import Smb.Level.Surface.LateKit

/-! # Slot 1's turn, a live goomba beside a live or defeated one -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem turn1_still : late.familiesOk (turnR [1]) (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ wholeOf 0) [tailCase (turnC 1) (offC 1) [offC 1],
      tailCase (turnC 1) (flagC 1) [flagC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem run1_live_live : late.familiesOk (turnR [0, 1] ++ meetR ++ allR) (.set [1]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0 ++ placeOf 1) [tailCase (turnC 1) (liveC 1 ++ liveC 0) [offC 1 ++ liveC 0, liveC 1 ++ liveC 0, deadC 1 ++ liveC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem run1_live_dead : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0 ++ placeOf 1) [tailCase (turnC 1) (liveC 1 ++ deadC 0) [offC 1 ++ deadC 0, liveC 1 ++ deadC 0, deadC 1 ++ deadC 0]]) = true := by native_decide

#print axioms turn1_still
#print axioms run1_live_live
#print axioms run1_live_dead

end Smb.Level.Surface
