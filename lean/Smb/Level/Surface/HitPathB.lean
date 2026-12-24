import Smb.Level.Surface.HitPathKit

/-! # The rest of a power-up's turn, with `full` -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem wide_in : late.tripOk (turnR [5]) (some (0xBC85, [powerBox 0xBC85 power])) none sixWide [] [turnBox 0xAF05 0xF9 5 power] [] = true := by native_decide
theorem wide_rests : quietW (turnR [5]) (powerBox 0xBC85 (power ++ [(0x23, .set [0])])) = true := by native_decide
theorem wide_low : quietW (turnR [5]) (powerBox 0xBCD2 (power ++ [(0x23, upto 0 6)])) = true := by native_decide
theorem wide_draws : ([0, 1, 2] : List (Fin 3)).all (fun b => late.familiesOk powerR (.set [5]) 0xBCD8 0xBCE4 0xF7
    (famOf (full ++ (turnStack ++ sixKept)) [tailCase (missTail 5) (power ++ [(Foe.high 5, highs b)]) [goneC 5 ++ unseenC 5, power]])) = true := by native_decide
theorem wide_gone : quietW powerR (powerBox 0xBCE4 (goneC 5 ++ unseenC 5)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem wide_met : late.tripOk powerR (some (0xAF08, sixEnds)) none sixBeforeW (cuts2 takes) [powerBox 0xBCE4 (ctrlC ++ power)] [] = true := by native_decide

end Smb.Level.Surface.Hits
