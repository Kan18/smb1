import Smb.Level.Surface.HitPower

/-! # From the movement of a power-up to the collision call, and from there to the end of its turn -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem power_draws : ([0, 1, 2] : List (Fin 3)).all (fun b => late.familiesOk powerR (.set [5]) 0xBCD8 0xBCE4 0xF7
    (famOf (his ++ (turnStack ++ sixKept)) [tailCase (missTail 5) (power ++ [(Foe.high 5, highs b)]) [goneC 5 ++ unseenC 5, power]])) = true := by native_decide
set_option maxRecDepth 100000 in
theorem power_gone : late.tripOk powerR (some (0xAF08, sixEnds)) none sixAll [] [powerBox 0xBCE4 (goneC 5 ++ unseenC 5)] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem power_met : late.tripOk powerR (some (0xAF08, sixEnds)) none sixBefore (cuts2 takes) [powerBox 0xBCE4 (ctrlC ++ power)] [] = true := by native_decide


end Smb.Level.Surface.Hits
