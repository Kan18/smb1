import Smb.Level.Surface.UnitSteerClock

/-!
# A frame of normal control, up to his routine and behind his collision: the checks

`$0E` = 8, `$747` = `$70B` = 0. `cells` are the cells that his movement, the collision and the map's theorems (`footOf`, `airOf`, `readX`, `hc`, `Site`) read, with
the block buffer around the pole and what the enemies' half asks for; they are kept from the pause test to `$B0E9` and from `$B15D` to `$AEF6`.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- His own cells, the screen's and the area's. Not there: the frame counter `$09`, which goes up. -/
def his : List UInt16 := [0x0A, 0x0B, 0x0C, 0x0E, 0x1D, 0x33, 0x45, 0x57, 0x6D, 0x86, 0x9F, 0xB5, 0xCE, 0x3A1, 0x400, 0x416, 0x433, 0x450, 0x456, 0x490, 0x499,
  0x4AC, 0x4AD, 0x4AE, 0x4AF, 0x6FF, 0x700, 0x701, 0x702, 0x703, 0x704, 0x705, 0x706, 0x707, 0x708, 0x709, 0x70A, 0x70B, 0x70C, 0x70D, 0x70E, 0x70F, 0x710, 0x711,
  0x713, 0x714, 0x716, 0x719, 0x71A, 0x71B, 0x71C, 0x71D, 0x722, 0x723, 0x746, 0x747, 0x74E, 0x754, 0x755, 0x756, 0x757, 0x759, 0x770, 0x772, 0x775]
/-- The block buffer's columns 4 to 8 on its first page, rows 0 to 12: `Shaft` and `Base`. -/
def mapCells : List UInt16 := (List.range 13).flatMap fun r => [4, 5, 6, 7, 8].map fun c => (0x500 + 16 * r + c).toUInt16
/-- The slots, as `headKept`, and the hammers. -/
def foes : List UInt16 := ([0, 1, 2, 3, 4] : List Foe).flatMap wholeOf ++ [0x14, 0x1B, 0x30, 0x31, 0x32, 0x6DE]
def cells : List UInt16 := his ++ mapCells ++ foes
def all : List UInt16 := cells ++ ticks

/-- The state that is asked for between two frames. -/
def stSteer : Cells := [(0x0E, .set [8]), (0x70B, .set [0]), (0x747, .set [0])]
/-- Around his routine: the return addresses, the buffer. -/
def stackC : Cells := moveStack ++ [(0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0]), (0x773, .set [0, 6])]
/-- At his routine. -/
def steerBox : Box := { extEntry 0xB0E9 0xF7 with cells := sorted ((0x0E, .set [8]) :: stackC) }

def headAll : Follow := { held := all }
def steerJs : List (Station late) := [(.must, pauseJoint late late_limits, headAll), (.gate, tickJ, headAll)]
def steerR : String := lastHints ++ pole ++ slide

set_option maxRecDepth 100000 in
theorem steer_start : late.startOk all = true := by native_decide
set_option maxRecDepth 100000 in
theorem steer_gate : late.gateOk headHints all = true := by native_decide
set_option maxRecDepth 100000 in
theorem steer_head : late.tripOk steerR (some (0xB0E9, [steerBox])) none headAll (cuts2 steerJs) [gateBox stSteer] [] = true := by native_decide

/-- Behind the collision: he walks on or holds the pole, and is on the screen. -/
def backC : Cells := (0x0E, .set [4, 8]) :: (0xB5, .set [1]) :: stackC
set_option maxRecDepth 100000 in
theorem steer_back : late.tripOk steerR (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with x := .top, cells := sorted bodyC }])) none headAll []
    [{ extEntry 0xB15D 0xF7 with x := .top, cells := sorted backC }] [] = true := by native_decide
theorem steer_move : late.stretchAt frameHints [8] [] = true := by native_decide

end Smb.Level.Surface.Steer
