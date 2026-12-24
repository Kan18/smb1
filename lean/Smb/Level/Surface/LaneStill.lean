import Smb.Level.Surface.LaneArea

/-! # Up to the enemies in a frame in which he is frozen: row 11 and all of `frozen` stay as they are -/
namespace Smb.Level.Surface.Lanes
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
set_option maxRecDepth 100000

/-- His own cells, and the stomps' count. -/
def frozen : List UInt16 := [0xB5, 0xCE, 0x9F, 0x433, 0x709, 0x70A, 0x4AC, 0x4AD, 0x4AE, 0x4AF, 0x3D0, 0x791, 0x6D, 0x86, 0x71A, 0x71B, 0x71C, 0x71D]
def frozenP : Follow := { held := (more poised).held ++ rowEleven ++ frozen }
def frozenF : Follow := { held := heldH ++ rowEleven ++ frozen, loose := [(0x0E, anyV)] }
def frozenJs : List (Station late) := [(.must, pauseJoint late late_limits, frozenP), (.gate, tickJoint late late_limits late_tock, frozenF)]
def frozenCells : List UInt16 := startCells ++ rowEleven ++ frozen
theorem still_start : late.startOk frozenCells = true := by native_decide
theorem still_gate : late.gateOk Open.headOf frozenCells = true := by native_decide
theorem still_head : stills.all (fun d => late.tripOk Open.headOf (some (0xAEF6, Easy.middle)) none frozenP (cuts2 frozenJs) [gateBox (stLull d)] []) = true := by native_decide

end Smb.Level.Surface.Lanes
