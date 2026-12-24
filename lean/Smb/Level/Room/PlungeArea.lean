import Smb.Level.Room.WideFrame

/-!
# The bonus room while he falls in: the area and the checks of a frame

He comes into the room at pixel 24, height 48, falling (`$1D` 2). `plunge` is `roomWide` with columns 1 to 3 of the block buffer empty in rows 0 to 10
and with the cells of `calmCells` at 0 (no block is bumped or waits to be put back). While he is at pixel 14 to 47 and above height 176 behind his
movement, the collision finds nothing: `plunge_head_ok` and `plunge_tail_ok` say that everything of his is as the movement left it, whatever his size.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- Columns 1 to 3, rows 0 to 10. -/
def plungeShaft : List UInt16 := (List.range 11).flatMap fun r => [1, 2, 3].map fun c => (0x500 + 16 * r + c).toUInt16
def plungeCells : Cells := calmCells ++ plungeShaft.map fun a => (a, .set [0])

def plunge : Area := { roomWide with G := paint roomWide.G plungeCells }

theorem plunge_limits : plunge.limitsOk = true := by native_decide
theorem plunge_spec : plunge.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem plunge_ext : plunge.ext.size = 0 := by native_decide
theorem plunge_timers : plunge.casesOk frameHints 0x8100 0x8119 0xFC clockRanges timerCases = true := by native_decide
theorem plunge_move : plunge.moveOk frameHints = true := by native_decide

/-- What a frame of the fall leaves alone but for his movement. -/
def plungeHeld : List UInt16 := behindCells ++ [0x416, 0x709, 0x70A, 0x74E]
def plungeWait : Follow := { held := wideWait.held ++ plungeHeld }
def plungeDown : Follow := { held := plungeWait.held.filter (· != 9) }
def plungeMove : Follow := { held := plungeHeld ++ clockCells }

/-- In front of his movement, and behind it. -/
def plungeState : Cells := wideState ++ xSpan 15 33 ++ [(0xB5, .set [1]), (0x1D, .set [2]), (0xCE, spanSet 48 128)]
def plungeAlt : Cells := xSpan 14 34 ++ [(0xB5, .set [1]), (0x1D, .set [2]), (0xCE, spanSet 48 128)]

def lastPlunge : List Box := [lastBox [(0x0E, .set [8]), (0x6DE, .set [0])]]

def plungeHead : List (Station plunge) :=
  [(.must, pauseJoint plunge plunge_limits, plungeWait), (.gate, timersJoint plunge plunge_timers, plungeDown),
    (.each, altJoint (moveJoint plunge plunge_limits plunge_move) [plungeAlt], plungeMove)]

theorem plunge_start : plunge.startOk plungeWait.held = true := by native_decide
end Smb.Level.Room
