import Smb.Level.Surface.LateKit

/-! # The fireballs, with slot 0 live -/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The slots 0 and 1 across the fireballs: a live goomba stays as it is or is defeated, and nothing else changes. -/
def fireKept : List UInt16 := bodyStack ++ looks ++ [0, 1].flatMap fun k : Foe => lookOf k ++ placeOf k

set_option maxRecDepth 100000 in
theorem fire_live_live : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (liveC 0 ++ liveC 1) [liveC 0 ++ liveC 1, liveC 0 ++ deadC 1, deadC 0 ++ liveC 1, deadC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_live_dead : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (liveC 0 ++ deadC 1) [liveC 0 ++ deadC 1, deadC 0 ++ deadC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_live_off : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (liveC 0 ++ offC 1) [liveC 0 ++ offC 1, deadC 0 ++ offC 1]]) = true := by native_decide
set_option maxRecDepth 100000 in
theorem fire_live_flag : late.familiesOk (turnR [0, 1] ++ hitR) .top 0xAEF6 0xAF01 0xF9
    (famOf fireKept [tailCase bodyC (liveC 0 ++ flagC 1) [liveC 0 ++ flagC 1, deadC 0 ++ flagC 1]]) = true := by native_decide

#print axioms fire_live_live
#print axioms fire_live_dead
#print axioms fire_live_off
#print axioms fire_live_flag

end Smb.Level.Surface
