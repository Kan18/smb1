import Smb.Level.Surface.LateKit

/-! # The turns of the slots 2 to 5 -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem turn2_still : late.familiesOk (turnR [2]) (.set [2]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 2) [tailCase (turnC 2) (offC 2) [offC 2],
      tailCase (turnC 2) (flagC 2) [flagC 2]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn3_still : late.familiesOk (turnR [3]) (.set [3]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 3) [tailCase (turnC 3) (offC 3) [offC 3],
      tailCase (turnC 3) (flagC 3) [flagC 3]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn4_still : late.familiesOk (turnR [4]) (.set [4]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 4) [tailCase (turnC 4) (offC 4) [offC 4],
      tailCase (turnC 4) (flagC 4) [flagC 4]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem turn5 : late.familiesOk (turnR [5]) (.set [5]) 0xAF05 0xAF08 0xF9
    (famOf (bodyStack ++ wholeOf 0 ++ wholeOf 1 ++ looksBut 5) [tailCase (turnC 5) (offC 5) [offC 5],
      tailCase (turnC 5) (itemC 0x2E) [offC 5, itemC 0x2E],
      tailCase (turnC 5) (itemC 0x30) [offC 5, itemC 0x30],
      tailCase (turnC 5) (itemC 0x31) [offC 5, itemC 0x31]]) = true := by native_decide

#print axioms turn2_still
#print axioms turn3_still
#print axioms turn4_still
#print axioms turn5

end Smb.Level.Surface
