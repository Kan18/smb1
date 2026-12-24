import Smb.Level.Surface.HitPathCut

/-! # The tail, with `full` -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem wide_floatey : pieceW 0xAF08 0xAF10 (.set [(5 : Foe).x]) (turnC 5) = true := by native_decide
theorem wide_draw : pieceW 0xAF10 0xAF1C .top bodyC = true := by native_decide
theorem wide_blocks : pieceW 0xAF1C 0xAF29 .top bodyC = true := by native_decide
theorem wide_whirl : pieceW 0xAF2C 0xAF32 .top bodyC = true := by native_decide
theorem wide_flag : pieceW 0xAF32 0xAF35 .top (bodyC ++ ctrlC) = true := by native_decide
theorem wide_colour : pieceW 0xAF38 0xAF67 .top bodyC = true := by native_decide
set_option maxRecDepth 100000 in
theorem wide_timer : late.tripOk lightR (some (0xAF38, [bodyBox 0xAF38])) none tailBeforeW (cuts2 leavesW) [ctrlBox 0xAF35 ctrlC] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem wide_end : late.tripOk lightR none none tailWide (cuts2 endW) [bodyBox 0xAF67] [] = true := by native_decide

end Smb.Level.Surface.Hits
