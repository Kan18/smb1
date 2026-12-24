import Smb.Level.Surface.StrollHeld
import Smb.Level.Surface.StrollShoveCuts

/-!
# From the pole into the stairs: cells, tables and cuts

With the screen's left edge from `$B67` to `$B6A` the pole is at the screen's right side. When he goes over from one of its sides he is 256 pixels or more from the left edge, and
`KeepOnscr` takes him for a man on the left: it puts him at the left edge, and that is in the stairs in front of the pole. There he stands at `$CE` = `$A0` on their lowest row and
walks through them to the right: the collision looks at his left side first, finds a stone, and is done, so bit 0 of `$490` (a wall on his right) stays set. The scroll is locked as long
as he is above `$AE`.

`stairsMap` is what is read of the stairs: the rows 8 to 10 of the columns 182 to 191. The loader draws the columns 214 to 223 over the same cells.

The numbers of this level: page `$0B`, the four edges, `lastStep` = `$DC` (pixel `$BDC`, the last one with a stone under his left foot), and the columns of the stairs.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## This level's numbers -/

def backEdges : List Nat := [0x67, 0x68, 0x69, 0x6A]
def lastStep : Nat := 0xDC
/-- He gets no further in the time that is asked for. -/
def lastPixel : Nat := 0xE3
/-- Row 8: a stone or nothing, up to the end of the stairs. Rows 9 and 10: stones. Behind the stairs: nothing. -/
def stairTile (c r : Nat) : VS := if 190 ≤ c then .set [0] else if r = 8 then .set [0, 0x61] else .set [0x61]
def stairsMap : Cells := (List.range 10).flatMap fun k => [8, 9, 10].map fun r => (Map.place (182 + k) r, stairTile (182 + k) r)

/-! ## On the pole: his routine and the collision in one -/

def backHints : String := poleFeetHints ++ trackAll stairsMap
def backPre (l : Nat) (p : UInt8 × UInt8) (ts : List UInt8) : Cells :=
  setAll (clingBody ++ [(0x33, .set [p.2]), (0x86, .set [p.1]), (0xCE, .set (ups 0xA0 0xA4)), (0x789, .set ts)] ++ heldEdge l ++ clearMap ++ stairsMap ++ autoCells 5 1)
def backRanges : List (UInt16 × UInt16) := (0x785, 0x785) :: (goesRanges ++ poleFeetRanges)
def backStaysRanges : List (UInt16 × UInt16) := backRanges.filter (·.1 != 0x789)
/-- He hangs on. -/
def backStill (p : UInt8 × UInt8) : Cells := (0xCE, .set [0xA0]) :: (0x9F, .set [0]) :: (0x433, .set [0]) :: (0x3A1, .set [0]) :: stillOn p.1 p.2
/-- He is in the stairs, a pixel right of the screen's left edge or at it. -/
def backIn (l : Nat) : Cells :=
  [(0x0E, .set [5]), (0x1D, .set [0]), (0x33, .set [2]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0B]), (0x86, .set [l.toUInt8, (l + 1).toUInt8]), (0xB5, .set [1]),
    (0x490, odds), (0xCE, .set [0xA0]), (0x9F, .set [0]), (0x433, .set [0]), (0x3A1, .set [0]), (0x789, .set [0x18])]
/-- Where he can hang: with the edge at `$B67` not on the pole's right side. -/
def backSpots : List (Nat × UInt8 × UInt8) := backEdges.map (·, 0x59, 1) ++ (backEdges.filter (· != 0x67)).map (·, 0x67, 2)
def staysBack : List (Cells × Cells) := backSpots.map fun s => (backPre s.1 s.2 waits24, backStill s.2)
/-- With the edge at `$B67` he is gone at the first go, otherwise at the second. -/
def goesBack : List (Cells × Cells) := backEdges.map fun l => (backPre l (0x59, 1) [0], if l = 0x67 then backIn l else (0x789, .set [0x18]) :: backStill (0x67, 2))
def goneBack : List (Cells × Cells) := (backEdges.filter (· != 0x67)).map fun l => (backPre l (0x67, 2) [0], backIn l)

/-! ## In the stairs: the collision -/

def stairHints : String := walkHints ++ trackAll stairsMap
def stairPre (px vs ys : List UInt8) : Cells :=
  setAll ([(0x1D, .set [0, 2]), (0x6D, .set [0x0B]), (0x86, .set px), (0x57, .set vs), (0xCE, .set ys), (0xB5, .set [1]), (0x9F, .set (ups 0 4)), (0x74E, .set [1]),
    (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])] ++ stairsMap ++ autoCells 5 1)
def steps : List UInt8 := ups 0x67 lastStep
/-- With some speed he goes through; at rest he is pushed by a pixel. -/
def stairBands : List (List UInt8) := (List.range 8).map fun k => ups (max 0x67 (0x60 + 16 * k)) (min lastStep (0x6F + 16 * k))
def stairGoes : List (Cells × Cells) := stairBands.map fun px => (stairPre px (ups 1 0x28) [0xA0], stoodAt 0xA0)
/-- One half of the pixels. -/
def stairPush (k : Nat) : List (Cells × Cells) := (steps.filter fun x => x.toNat % 2 == k).map fun x => (stairPre [x] [0] [0xA0], stoodAt 0xA0 ++ [(0x6D, .set [0x0B]), (0x86, .set [x, x + 1]), (0x57, .set [0])])
/-- Behind the stairs he falls. -/
def stairOff : List (Cells × Cells) := [(stairPre [(lastStep + 1).toUInt8] (ups 1 0x28) (ups 0xA0 0xAA), openAir), (stairPre (ups (lastStep + 2) lastPixel) anyPace (ups 0xA0 0xAA), openAir)]
def stairSlip : List (Cells × Cells) := [(stairPre [(lastStep + 1).toUInt8] [0] (ups 0xA0 0xAA), openAir ++ [(0x6D, .set [0x0B]), (0x86, .set [(lastStep + 1).toUInt8, (lastStep + 2).toUInt8]), (0x57, .set [0])])]

/-! ## The cuts of a frame -/

def stairsAt : List UInt16 := stairsMap.map (·.1)
/-- What the frame follows besides `poleHead5`: the stairs. -/
def backHead : Follow := { held := stairsAt ++ poleHead5.held }
def backPast : Follow := { held := stairsAt ++ polePast5.held }
def backTail : Follow := { held := stairsAt ++ clearTail.held, loose := clearTail.loose }
/-- His routine and the collision in one, on the pole or in the stairs. -/
def backAll : List (UInt16 × UInt16) := backRanges ++ autoRanges ++ shoveRanges
def backNew : Cells := [(0x0E, .set [5]), (0x1D, .set [0, 2, 3]), (0xCE, .set (ups 0xA0 0xAA)), (0xB5, .set [1]), (0x490, odds)]
def backCut : Cut where
  pc := 0xB0E9
  pre b := clingCut.pre b && (autoCut last.G).pre b
  after b := [pastBox b 0xB15D backAll backNew]
def headCutsBack : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, backHead), (.gate, masterCut, backHead), (.must, backCut, backPast)]
def tailCutsBack : List (Play.Kind × Cut × Follow) := [(.must, loadCutM, backTail)]
def backWatch : List UInt16 := backHead.held ++ slots ++ [0x70B]
def stBack : Cells := stClear ++ stairsMap
/-- At the enemies. The stairs' tiles are known there: under a tile `$23` an enemy would write to the buffer. -/
def lastBack : List Box := lastClear.map fun b => { b with cells := sorted (b.cells ++ stairsMap) }
/-- `colHints`, and the stairs' columns apart. -/
def backColHints : String := String.join (["e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7", "e40b e41e"].map fun s => "splitcb 6 " ++ s ++ " 4 9 d d0 d6 e0\n")
def backHeadHints : String := poleHeadHints5 ++ trackAll stairsMap
def backTailHints : String :=
  let h := gripTailHints ++ "\ntrack 490\n" ++ trackAll idle ++ Map.markHints ++ backColHints ++ trackAll clearMap ++ trackAll stairsMap
  h ++ moreReads (clearMap ++ stairsMap) (last.text ++ h)

end Smb.Level.Surface.Home
