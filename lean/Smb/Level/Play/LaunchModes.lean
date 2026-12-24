import Smb.Level.Play.Route

/-!
# The first 31 frames of play: Mario's heights, and the cells that are followed

A frame has these parts: up to his routine (`launch0`), the collision before he lands (`launch1`) and behind it (`launch2`),
and the rest with the game timer (`launch3`).
-/
namespace Smb.Level.Play
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def setCells (b : Box) (l : Cells) : Box := { b with cells := l.foldl (fun acc d => Cells.set acc d.1 d.2) b.cells }
def span (a b : Nat) : VS := .set ((List.range (b + 1 - a)).map fun i => (a + i).toUInt8)

/-- Mario behind his routine: in the air, at the ground's height with a small speed downwards, or on the ground. -/
def heights : List Cells := [
  [(0x1D, .set [1]), (0xCE, span 0x15 0xAF)],
  [(0x1D, .set [1]), (0xCE, span 0xB0 0xB4), (0x9F, span 0 5)],
  [(0x1D, .set [0]), (0xCE, .set [0xB0]), (0x9F, .set [0]), (0x433, .set [0])]]

/-- What `RunGameTimer` writes. -/
def timerRanges : List (UInt16 × UInt16) :=
  [(0, 0), (2, 3), (0xFC, 0xFC), (0x133, 0x139), (0x1F5, 0x1F9), (0x300, 0x33F), (0x787, 0x787), (0x7F5, 0x7FA)]

def digits : List UInt16 := [0x137, 0x138, 0x7F8, 0x7F9, 0x7FA]
def upright : List UInt16 := [0xCE, 0x9F, 0x433, 0x416, 0x709, 0x70A, 0x1D, 0xB5]

/-- Up to his routine. -/
def launch0 : Follow := { held := beforeMove.held ++ [0xCE, 0x416, 0x709, 0xB5] ++ digits }
/-- During the collision, before he lands: a jump that starts and ends in one frame counts as state 2. -/
def launch1 : Follow := { held := (colliding.held ++ upright ++ digits).filter (· != 0x1D), loose := [(0x1D, .set [2])] }
/-- Behind the landing. -/
def launch2 : Follow where
  held := (colliding.held ++ upright ++ digits).filter fun a => ![0xCE, 0x9F, 0x433, 0x1D].contains a
  loose := [(0xCE, .set [0xB0]), (0x9F, .set [0]), (0x433, .set [0]), (0x1D, .set [0])]
/-- Behind the collision nothing is done to him. -/
def launch3 : Follow := { held := 0x0E :: colliding.held ++ upright ++ digits }

/-- Mario behind the collision, with what the rest of the frame needs of the state there. -/
def launchLast : UInt16 × List Box :=
  let b : Box := { extEntry 0xB15D 0xF7 with cells := [] }
  let e : Cells := [(0x340, .set [0]), (0x773, .set [0]), (0x1F8, .set [0xF5]), (0x1F9, .set [0xAE]), (0x1FA, .set [0x77]), (0x1FB, .set [0x81]),
    (0x0E, .set [8]), (0x704, .set [0]), (0x714, .set [0]), (0x754, .set [1]), (0x770, .set [1]), (0x772, .set [3])]
  (0xB15D, [heights[0]!, heights[2]!].map fun h => setCells b (e ++ h))

end Smb.Level.Play
