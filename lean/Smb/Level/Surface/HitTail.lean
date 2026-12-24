import Smb.Level.Surface.HitWays
import Smb.Level.Surface.LateOwnTail

/-!
# From the last turn to the end of the frame, with `his` cells: under control, and out of it
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- As `pieceOk`; `P` holds at both ends. -/
def pieceOk (pc e : UInt16) (x : VS) (l l' : Cells) : Bool := Surface.pieceOk lightR pc e x .top ownAll.held l l'
theorem tail_floatey : pieceOk 0xAF08 0xAF10 (.set [(5 : Foe).x]) (turnC 5) bodyC = true := by native_decide
/-- The drawing writes `$70B` only when it is not 0. -/
theorem tail_draw : pieceOk 0xAF10 0xAF1C .top (bodyC ++ [(0x70B, .set [0])]) bodyC = true := by native_decide
theorem tail_blocks : pieceOk 0xAF1C 0xAF29 .top bodyC bodyC = true := by native_decide
theorem tail_whirl : pieceOk 0xAF2C 0xAF32 .top bodyC bodyC = true := by native_decide
theorem tail_flag : pieceOk 0xAF32 0xAF35 .top (bodyC ++ ctrlC) bodyC = true := by native_decide
theorem tail_colour : pieceOk 0xAF38 0xAF67 .top bodyC bodyC = true := by native_decide
def ownEnd : List (Station late) := [(.opt, lateLoadJ, ownAll)]
set_option maxRecDepth 100000 in
theorem tail_end : late.tripOk lightR none none ownAll (cuts2 ownEnd) [bodyBox 0xAF67] [] = true := by native_decide

end Smb.Level.Surface.Hits
