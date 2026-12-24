import Smb.Level.Surface.LateFireLive

/-! # The fireballs, with slot 0 flag -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem fire_flag_live : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (flagC 0 ++ liveC 1) [flagC 0 ++ liveC 1, flagC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_flag_dead : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (flagC 0 ++ deadC 1) [flagC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_flag_off : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (flagC 0 ++ offC 1) [flagC 0 ++ offC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_flag_flag : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (flagC 0 ++ flagC 1) [flagC 0 ++ flagC 1]]) = true := by native_decide

#print axioms fire_flag_live
#print axioms fire_flag_dead
#print axioms fire_flag_off
#print axioms fire_flag_flag

end Smb.Level.Surface
