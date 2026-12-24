import Smb.Level.Surface.LateKit

/-! # Slot 0's turn, and the ends of both turns without a live goomba -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem turn0_still : late.familiesOk (turnR [0]) (.set [0]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ wholeOf 1) [tailCase (turnC 0) (offC 0) [offC 0],
      tailCase (turnC 0) (flagC 0) [flagC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn0_dead : late.familiesOk (turnR [0]) (.set [0]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ looks ++ wholeOf 1) [tailCase (turnC 0) (deadC 0) [offC 0, deadC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem run0_live : late.familiesOk (turnR [0]) (.set [0]) 0xC8E0 0xC8FA 0xF7
    (famOf (turnStack ++ looks ++ wholeOf 1 ++ placeOf 0) [tailCase (turnC 0) (liveC 0) [offC 0, liveC 0, deadC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem move0_off : late.familiesOk (turnR [0]) (.set [0]) 0xC8FA 0xD6D5 0xF7
    (famOf (8 :: turnStack ++ looks ++ wholeOf 1) [tailCase (turnC 0) (offC 0) [offC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem move0_dead : late.familiesOk (turnR [0]) (.set [0]) 0xC8FA 0xD6D5 0xF7
    (famOf (8 :: turnStack ++ looks ++ wholeOf 1) [tailCase (turnC 0) (deadC 0) [offC 0, deadC 0]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem move1_off : late.familiesOk (turnR [1]) (.set [1]) 0xC8FA 0xD6D5 0xF7
    (famOf (8 :: turnStack ++ looks ++ wholeOf 0) [tailCase (turnC 1) (offC 1) [offC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem move1_dead : late.familiesOk (turnR [1]) (.set [1]) 0xC8FA 0xD6D5 0xF7
    (famOf (8 :: turnStack ++ looks ++ wholeOf 0) [tailCase (turnC 1) (deadC 1) [offC 1, deadC 1]]) = true := by native_decide

#print axioms turn0_still
#print axioms turn0_dead
#print axioms run0_live
#print axioms move0_off
#print axioms move0_dead
#print axioms move1_off
#print axioms move1_dead

end Smb.Level.Surface
