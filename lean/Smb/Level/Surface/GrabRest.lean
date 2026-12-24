import Smb.Level.Surface.GrabKit

/-! # The start of the frame, and the check of the second half for anyone not on the pole -/
namespace Smb.Level.Surface.Grab
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def cellsG : List UInt16 := [0x0E, 0x723, 0x746]
theorem grab_start : last.startOk cellsG = true := by native_decide
theorem grab_gate : last.gateOk headHints cellsG = true := by native_decide
set_option maxRecDepth 100000 in
theorem tail_free : tailTOk freeT = true := by native_decide

end Smb.Level.Surface.Grab
