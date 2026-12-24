import Smb.Level.Surface.StrollStairs

/-!
# On the pole behind the slide, with the screen's left edge from `$B68` to `$B6A`: tables and cuts

From `$C59` he goes over to `$C67`, and hangs there while `$789` runs. (With the edge at `$B67` he does not get there.) His routine and the collision are in one table, `$B0E9` to `$B15D`, as in `StrollStairs`,
but for any height from `$45` to `$A4`, and without the stairs' tiles.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- This level's edges: `$B00 + l`. -/
def rimEdges : List Nat := [0x68, 0x69, 0x6A]

def rimPre (l : Nat) (p : UInt8 × UInt8) (ys ts : List UInt8) : Cells :=
  setAll (clingBody ++ [(0x33, .set [p.2]), (0x86, .set [p.1]), (0xCE, .set ys), (0x789, .set ts)] ++ heldEdge l ++ clearMap ++ autoCells 5 1)
/-- In the air, and on the block. -/
def rimYs : List (List UInt8) := [ups 0x45 0x7F, ups 0x80 0x9F, ups 0xA0 0xA4]
/-- He hangs at `$C67`. -/
def rimStill : Cells := (0xCE, .set (ups 0x45 0xA0)) :: stillOn 0x67 2
def rimStays : List (Cells × Cells) := rimEdges.flatMap fun l => rimYs.map fun ys => (rimPre l (0x67, 2) ys waits24, rimStill)
def rimOver : List (Cells × Cells) := rimEdges.flatMap fun l => rimYs.map fun ys => (rimPre l (0x59, 1) ys [0], (0x789, .set [0x18]) :: rimStill)

def rimNew : Cells := [(0x0E, .set [5]), (0x1D, .set [3]), (0xCE, .set (ups 0x45 0xA0)), (0xB5, .set [1]), (0x490, odds)]
def rimCut : Cut where
  pc := 0xB0E9
  pre := clingCut.pre
  after b := [pastBox b 0xB15D backRanges rimNew]
def headCutsRim : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, poleHead5), (.gate, masterCut, poleHead5), (.must, rimCut, polePast5)]

end Smb.Level.Surface.Home
