import Smb.Level.Surface.GripStart
import Smb.Level.Surface.GripEnds
import Smb.Level.Play.StandCuts

/-!
# The frame in `last` in which an interruption ends: up to the enemies

`$747` has come to its last value, so his routine is not run: `$0E` is set to 8 and `$747` to 0, and nothing else is done to him. From the enemies on it is a frame of normal control (`GripTail8`).
-/
namespace Smb.Level.Surface.Wake
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Stride
open Smb.Level.Surface.Halt (lastKit)

/-- A paused frame leaves all of him alone: `Idle.standing`, and his size. -/
def lain : List UInt16 := 0x754 :: Idle.standing
def wait : Follow := withMore lain sightWait
/-- The cells of the start. -/
def cells : List UInt16 := lain ++ Grip.cells
theorem start_ok : last.startOk cells = true := by native_decide
theorem gate_ok : last.gateOk headHints cells = true := by native_decide

def head : List (Station last) := [(.must, pauseJoint last lastKit.lim, wait), (.gate, lastKit.tickJ, withMore [0x755] (lockHolds waking))]
/-- `e`: what interrupts him; `u`: the last value of `$747`. -/
def st (e u : UInt8) : Cells := stLast e u ++ [(0x746, .set [0])]
def HeadOk (e u : UInt8) : Prop := last.tripOk headHints (some (0xAEF6, [Grip.endG 8])) none wait (cuts2 head) [gateBox (st e u)] [] = true
theorem hurt_ok : HeadOk 0xA 0xC9 := by unfold HeadOk; native_decide
theorem grown_ok : HeadOk 9 0xC5 := by unfold HeadOk; native_decide
theorem flower_ok : HeadOk 0xC 0xC1 := by unfold HeadOk; native_decide

end Smb.Level.Surface.Wake
