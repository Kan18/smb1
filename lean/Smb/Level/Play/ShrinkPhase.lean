import Smb.Level.Play.ShrinkCuts

/-! # The short checks for the picture's count `$70B` in the other frames of an interruption (see `ShrinkCuts`): he grows (`$0E` = 9), takes a flower (`$C`), or is hurt (`$A`) -/
namespace Smb.Level.Play.Shrink
open Smb.Level Smb.Sum Smb.Level.Play.Idle Smb.Abs

/-! ## From the pause test to the enemies, where his routine is not run -/

def grownC : Cells := [(0x0E, .set [9]), (0x747, bytes (within 0xC6 0xF8)), (0x70B, .set [1])]
theorem grown_ok : frontOk goingHints grownC stillM 0xAEF6 0xF9 [] = true := by native_decide
def stay9C : Cells := [(0x0E, .set [9]), (0x747, bytes fun u => within 0xC6 0xFF u && u != 0xF9), (0x70B, .set [0])]
def stayCC : Cells := [(0x0E, .set [0xC]), (0x747, bytes (within 0xC2 0xFF)), (0x70B, .set [0])]
def stayAC : Cells := [(0x0E, .set [0xA]), (0x747, bytes (within 0xF2 0xFF)), (0x70B, .set [0])]
theorem stay9_ok : frontOk goingHints stay9C stillM 0xAEF6 0xF9 [] = true := by native_decide
theorem stayC_ok : frontOk goingHints stayCC stillM 0xAEF6 0xF9 [] = true := by native_decide
theorem stayA_ok : frontOk goingHints stayAC stillM 0xAEF6 0xF9 [] = true := by native_decide
def onceC (e u : UInt8) : Cells := [(0x0E, .set [e]), (0x747, .set [u]), (0x70B, .set [0])]
/-- `$70B` and `$70D` are kept apart, as the change of size begins here. -/
def beginHints : String := goingHints ++ "\ntrack 70b\ntrack 70d\n"
theorem begin9_ok : frontOk beginHints (onceC 9 0xF9) growM 0xAEF6 0xF9 beginC = true := by native_decide
theorem beginA_ok : frontOk beginHints (onceC 0xA 0xF1) growM 0xAEF6 0xF9 beginC = true := by native_decide
theorem wake9_ok : frontOk goingHints (onceC 9 0xC5) wakeM 0xAEF6 0xF9 awakeC = true := by native_decide
theorem wakeC_ok : frontOk goingHints (onceC 0xC 0xC1) wakeM 0xAEF6 0xF9 awakeC = true := by native_decide
theorem wakeA_ok : frontOk goingHints (onceC 0xA 0xC9) wakeM 0xAEF6 0xF9 awakeC = true := by native_decide

/-! ## Hurt, and the picture is done: he moves -/

theorem step_ok : passing.stretchAt frameHints [0xA] [] = true := by native_decide
def stepJ : Joint passing := moveJointAt passing passing_limits [0xA] step_ok
theorem step_leg : passing.tripOk goingHints (some (0xB15A, [box 0xB15A 0xF7 (hurtC [0] ++ homeC)])) none stillM (cuts2 [(.must, stepJ, stillM)]) [box 0xB0E9 0xF7 (hurtC [0] ++ homeC)] [] = true := by native_decide

/-! ## In control again, up to the end of the frame -/

theorem look8_ok : passing.tripOk goingHints (some (0xAF19, [box 0xAF19 0xF9 []])) none onlyM [] [box 0xAF10 0xF9 [(0x70B, .set [0])]] [] = true := by native_decide
theorem rest8_ok : passing.tripOk goingHints none none onlyM (cuts2 (restJs onlyM)) [box 0xAF19 0xF9 [Idle.hundreds, Idle.early, (0x70B, .set [0])]] [] = true := by native_decide

end Smb.Level.Play.Shrink
