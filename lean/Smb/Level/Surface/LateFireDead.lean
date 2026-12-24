import Smb.Level.Surface.LateFireLive

/-! # The fireballs, with slot 0 dead -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem fire_dead_live : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (deadC 0 ++ liveC 1) [deadC 0 ++ liveC 1, deadC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_dead_dead : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (deadC 0 ++ deadC 1) [deadC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_dead_off : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (deadC 0 ++ offC 1) [deadC 0 ++ offC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_dead_flag : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (deadC 0 ++ flagC 1) [deadC 0 ++ flagC 1]]) = true := by native_decide

#print axioms fire_dead_live
#print axioms fire_dead_dead
#print axioms fire_dead_off
#print axioms fire_dead_flag

end Smb.Level.Surface
