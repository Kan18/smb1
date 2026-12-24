import Smb.Level.Pipe.LaunchArea

/-!
# The first 31 frames of play, from any first control: the area

`Pipe.launchA` fits the first control at charge 163 only. `Wide.launchA` is the same area without what it says of `spare`, so it fits every first
control. This file, `WideChecks`, `WideGate` and `WideJoints` are `LaunchArea`, `LaunchChecks`, `LaunchGate` and `LaunchJoints` for it. The
frame check has the pause as a gate of its own here (`launchJs1`), so that a paused run is told from the others.
-/
namespace Smb.Level.Pipe.Wide
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level.Stride

/-- The bytes that the area `Pipe.launchA` asks for only because the first control at charge 163 has them: the part of the stack page that
nothing writes, and the digits of the top score. Here they are as in `blank`. -/
def spare (i : UInt16) : Bool := (0x160 ≤ i && i < 0x1E0) || (0x7D7 ≤ i && i ≤ 0x7F4)
def launchA : Area := { Pipe.launchA with G := (Array.range 0x800).map fun n => gAt (if spare n.toUInt16 then blank.G else Pipe.launchA.G) n.toUInt16 }


/-- The sets that the movement is checked with: `blank`'s for the cells that it writes. -/
def launchB : Area := { launchA with
  G := (Array.range 0x800).map fun n => gAt (if inRanges moveRanges n.toUInt16 then blank.G else launchA.G) n.toUInt16 }

def launchMove : Cut := let c := moveCut launchA.G; { c with after := fun b => (c.after b).flatMap fun x => heights.map (setCells x) }

/-- `LandPlyr`. -/
def launchLand : Cut := { markAt 0xDD44 with pre := fun b => (known launchA.G b 0xCE).sub (span 0xB0 0xB4) }

/-- The call of `RunGameTimer`. -/
def launchTimer : Cut where
  pc := 0xAF35
  pre b := b.s == 0xF9 && b.p.sub (.set flags) && ([(0x1FA, .set [0x77]), (0x1FB, .set [0x81])] : Cells).all (fun c => (known launchA.G b c.1).sub c.2) &&
    b.cells.all fun c => decide (c.1 < 0x800)
  after b := [{ b with
    pc := 0xAF38, a := .top, x := .top, y := .top, p := .set flags,
    cells := b.cells.filter fun c => !inRanges timerRanges c.1 }]

theorem launch_limits : launchA.limitsOk = true := by native_decide
set_option maxRecDepth 100000 in
theorem launch_move : launchB.moveOk frameHints = true := by native_decide


end Smb.Level.Pipe.Wide
