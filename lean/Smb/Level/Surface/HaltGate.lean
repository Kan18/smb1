import Smb.Level.Surface.HaltPole

/-! # The start of a frame up to the pause test, in `last`, with every cell that `Halt.headS` follows -/
namespace Smb.Level.Surface.Halt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride

def cellsS : List UInt16 := 0x746 :: allCells
theorem halt_start : last.startOk cellsS = true := by native_decide
theorem halt_gate : last.gateOk headHints cellsS = true := by native_decide

end Smb.Level.Surface.Halt
