import Smb.Level.Play.Route
import Smb.Level.Play.Stages
import Smb.Level.Play.EarlyWalk
import Smb.Level.Play.LaunchModes
import Smb.Level.Play.Launch31Data
import Smb.Level.Pipe.Blank
import Smb.Sim.Timer.Leaf

/-!
# The first 31 frames of play in 1-1: the area and its checks

`launchA` is the main area with small sets: Mario is on the first five blocks, the screen has not moved, nothing but him is on
the map, the level loader rests. The cuts of a frame: his routine (`launchMove`, with one box for each case of his height: in
the air, at the ground's height, on the ground), the landing at `$DD44`, and the game timer.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def launchA : Area := .ofText Play.launch31Text

/-- Besides the hints for a frame in normal control: his height is kept apart in the code of the collision. -/
def launchHints : String := walkHints ++ "
track ce
inline dc64
inline e3e8
inline e3e9
inline e3ec
splitcr 1d b15a b15d
splitcb ce b15a b15d b0
splitcr 1d dc64 dfc0
splitcb ce dc64 dfc0 b0
splitcr 1d e3e8 e432
splitcb ce e3e8 e432 b0
splitcr eb dd62 de00
splitcr 0 dd62 de00
splitcr eb e3e8 e432
splitcr 0 e3e8 e432
"

/-- Behind the collision a part starts at the stack level of its caller. -/
def launchTailHints : String := launchHints ++ "\nroots FF\n"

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

end Smb.Level.Pipe
