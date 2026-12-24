import Smb.Level.Surface.LateKit

/-! # Slot 1's turn, a defeated goomba -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem turn1_dead_live : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0) [tailCase (turnC 1) (deadC 1 ++ liveC 0) [offC 1 ++ liveC 0, deadC 1 ++ liveC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn1_dead_dead : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0) [tailCase (turnC 1) (deadC 1 ++ deadC 0) [offC 1 ++ deadC 0, deadC 1 ++ deadC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn1_dead_off : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0) [tailCase (turnC 1) (deadC 1 ++ offC 0) [offC 1 ++ offC 0, deadC 1 ++ offC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn1_dead_flag : late.familiesOk (turnR [0, 1] ++ meetR) (.set [1]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ lookOf 0 ++ [0x1E] ++ placeOf 0) [tailCase (turnC 1) (deadC 1 ++ flagC 0) [offC 1 ++ flagC 0, deadC 1 ++ flagC 0]]) = true := by native_decide

#print axioms turn1_dead_live
#print axioms turn1_dead_dead
#print axioms turn1_dead_off
#print axioms turn1_dead_flag

end Smb.Level.Surface
