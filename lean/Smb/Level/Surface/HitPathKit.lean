import Smb.Level.Surface.HitFar

/-!
# The second half of a frame with all the cells the path by the pole looks at: the checks' statements

`half_but` keeps `hisBut`. Here the ten cells of `Soon.pathCells` that are missing there are added (`wide`), and what `HitPower` and `HitTail` check of the power-up's
turn and of the tail is checked for `full`. When he is out of control nothing is said of him, so `HitSix` and `HitTailOut` serve as they are.
-/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- His place, his speed and force across, his facing and moving direction, the friction and speed limits, and what he collides with. -/
def wide : List UInt16 := [0x57, 0x705, 0x33, 0x45, 0x700, 0x703, 0x6D, 0x86, 0x400, 0x490]
def full : List UInt16 := hisBut ++ wide
def fullBut : List UInt16 := full.filter (· != 0x0E)

/-! ## The power-up -/

def sixWide : Follow := { held := full ++ sixKept }
def sixBeforeW : Follow := { held := fullBut ++ sixKept, loose := outC }
def movesW (pc e : UInt16) (v : VS) : Bool := late.familiesOk (turnR [5]) (.set [5]) pc e 0xF7
  (famOf (full ++ (turnStack ++ sixKept)) [tailCase (missTail 5) (power ++ [(0x23, v)]) [power]])
/-- From `y` to the end of the turn, and nothing happens to him. -/
def quietW (hints : String) (y : Box) : Bool := late.tripOk hints (some (0xAF08, sixEnds)) none sixWide [] [y] []

/-! ## The tail -/

def tailWide : Follow := { held := full ++ allKept.held }
def pieceW (pc e : UInt16) (x : VS) (l : Cells) : Bool := Surface.pieceOk lightR pc e x .top tailWide.held l bodyC
def tailBeforeW : Follow := { held := fullBut ++ allKept.held, loose := outC }
def tailSoftW (l : Cells) : Follow := { held := fullBut ++ allBut0, loose := outC ++ l }
def endW : List (Station late) := [(.opt, lateLoadJ, tailWide)]

end Smb.Level.Surface.Hits
