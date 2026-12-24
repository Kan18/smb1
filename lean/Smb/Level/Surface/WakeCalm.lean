import Smb.Level.Surface.WakeKit
import Smb.Level.Surface.HaltRoute

/-!
# No enemy hurts him in the frame in which an injury ends

`$79E` is still 8 then. The checks for `last`: up to the enemies with `$79E` held, and from there on with `$79E` = 8 known: `$0E` is set to 9, `$B` or `$C` only.
Where a jump started and how long it is held (`$708`, `$706`) stays: his routine does not run in that frame.
-/
namespace Smb.Level.Surface.Wake
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Surface.Halt (lastKit)

/-- What a waiting jump remembers. -/
def leapC : List UInt16 := [0x706, 0x708]
def blinkM : Follow := { held := [0x79E, 0x0E, 0x747, 0x70B, 0x70D, 0x09] ++ leapC }
/-- From the end of the interruption on. -/
def freshM : Follow := { held := 0x79E :: leapC, loose := [(0x0E, .set [8]), (0x747, .set [0])] }
def blinkCells : List UInt16 := [0x79E, 0x0E, 0x747, 0x70B, 0x70D, 0x09] ++ leapC ++ [0x746]
def blinkHead : List (Station last) := [(.must, pauseJoint last lastKit.lim, blinkM), (.gate, lastKit.tickJ, freshM)]
def blinkSt : Cells := stLast 0xA 0xC9 ++ [(0x746, .set [0]), (0x79E, .set [8])]
/-- At the enemies. -/
def blinkEnd : Box := tailBox [] 8 [(0x70B, .set [0])] [(0x747, .set [0]), (0x79E, .set [8])]
theorem blink_start : last.startOk blinkCells = true := by native_decide
theorem blink_gate : last.gateOk headHints blinkCells = true := by native_decide
theorem blink_head : last.tripOk (headHints ++ "\ntrack 79e\n") (some (0xAEF6, [blinkEnd])) none blinkM (cuts2 blinkHead) [gateBox blinkSt] [] = true := by native_decide

/-- A power-up, or the time is up. -/
def sparedV : List UInt8 := [9, 0xB, 0xC]
theorem spared_puts : last.puts (hitCells sparedV) = true := by native_decide
def sparedJ : Joint last := hitJoint last lastKit.lim sparedV spared_puts
def sparedM : Follow := { held := 0x0E :: leapC }
theorem spared_keeps : last.loadKeeps (0x0E :: leapC) = true := by native_decide
/-- The level loader leaves these alone too. -/
def bringJ : Joint last := loadJointIn last lastKit.lim lastKit.need lastKit.fits lastKit.loads (0x0E :: leapC) spared_keeps
def sparedTail : List (Station last) := [(.opt, sparedJ, sparedM), (.opt, sparedJ, sparedM), (.must, bringJ, sparedM)]
def SparedOk : Prop := last.tripOk (tailHints ++ "track 79e\n") none none sparedM (cuts2 sparedTail) [blinkEnd] [] = true

end Smb.Level.Surface.Wake
