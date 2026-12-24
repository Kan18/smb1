import Smb.Level.Surface.StrollCuts
import Smb.Level.Surface.CastleSliding
import Smb.Level.Surface.CastlePace

/-!
# The way from the pole to the castle is clear: cells, cuts and boxes

`stroll_any` leaves two ways out: a wall on his right, and a fall out of the screen. Between the pole and pixel `$CC2` neither can happen, because of the tiles: in the columns 199
to 204 there is nothing above the floor, and the floor has no hole. `clearMap` is these tiles, with the pole's columns; besides `way` it has rows 0 to 7.

`feetCases` is the collision (`$B15A` to `$B15D`) for all heights at once, in three parts by his pixel: above the block (`$C6B`, `$C6C`), beside it (`$C6D`), behind it.
The frame is that of `StrollCuts`, with this table in the place of the push at a wall, and the map followed.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## The map -/

/-- Rows 0 to 7 of the columns 201 to 204: nothing. -/
def farSky : Cells := [9, 10, 11, 12].flatMap fun c => (List.range 8).map fun r => ((0x500 + 16 * r + c : Nat).toUInt16, VS.set [0])
/-- Rows 0 to 7 from the pole to the castle. -/
def clearSky : Cells := highRows ++ farSky
def clearMap : Cells := way ++ clearSky

/-! ## The collision -/

/-- What the collision reads of him; `$57` only beside the block. -/
def feetPre (px vs st ys : List UInt8) : Cells :=
  setAll ([(0x1D, .set st), (0x6D, .set [0x0C]), (0x86, .set px), (0x57, .set vs), (0xCE, .set ys), (0xB5, .set [1]), (0x9F, .set (ups 0 4)), (0x74E, .set [1]),
    (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])] ++ clearMap ++ autoCells 5 1)
def openAir : Cells := [(0x0E, .set [5]), (0x490, odds), (0x1D, .set [2])]
def stoodAt (y : UInt8) : Cells := [(0x0E, .set [5]), (0x490, odds), (0x1D, .set [0]), (0xCE, .set [y]), (0x9F, .set [0]), (0x433, .set [0]), (0xB5, .set [1])]
def onBlock : List UInt8 := [0x6B, 0x6C]
def beyond : List UInt8 := ups 0x6E 0xC2
def anyPace : List UInt8 := ups 0 0x28
/-- In the air: his height and his fall are left alone. -/
def airCases : List (Cells × Cells) :=
  [(feetPre onBlock anyPace [0, 2] (ups 0 0x7F), openAir), (feetPre onBlock anyPace [0, 2] (ups 0x80 0x9F), openAir),
    (feetPre [0x6D] (ups 1 0x28) [0, 2] (ups 0 0x7F), openAir), (feetPre [0x6D] (ups 1 0x28) [0, 2] (ups 0x80 0xAF), openAir),
    (feetPre beyond anyPace [0, 2] (ups 0 0x7F), openAir), (feetPre beyond anyPace [0, 2] (ups 0x80 0xAF), openAir)]
/-- He comes down on the block or on the ground, or stands there. -/
def groundCases : List (Cells × Cells) :=
  [(feetPre onBlock anyPace [0, 2] (ups 0xA0 0xA4), stoodAt 0xA0), (feetPre [0x6D] (ups 1 0x28) [0, 2] (ups 0xB0 0xB4), stoodAt 0xB0), (feetPre beyond anyPace [0, 2] (ups 0xB0 0xB4), stoodAt 0xB0)]
def feetHints : String := walkHints ++ trackAll clearMap

/-! ## The frame -/

def skyAt : List UInt16 := clearSky.map (·.1)
/-- What the frame follows besides `StrollCuts`: his height, the blocks at rest, the loader, the map. -/
def clearMore : List UInt16 := [0xCE, 0xB5] ++ wayHeld ++ skyAt
def clearHead : Follow := { held := strollHead.held ++ ([0x26, 0x27] ++ clearMore) }
/-- Behind his movement, up to the collision. -/
def clearPast : Follow := { held := strollKeep ++ fallCells ++ [0x490] ++ ([0x26, 0x27] ++ clearMore) }
/-- The lock of the scroll is for the frames on the pole, which have the same second half (`StrollPole`). -/
def clearTail : Follow := { held := strollTail.held ++ 0x723 :: clearMore, loose := [(0x26, .set [0]), (0x27, .set [0])] }

/-- Pixels `$C00 + p`, behind his movement. -/
def clearAt (p : List UInt8) : Cells := (0x490, odds) :: (reachAt 0 0).filter (·.1 != 0x86) ++ [(0x86, .set p)]
def clearBands : List Cells := [clearAt onBlock, clearAt [0x6D], clearAt beyond]

def feetNew : Cells := [(0x0E, .set [5]), (0x490, odds), (0x1D, .set [0, 2]), (0xB5, .set [1])]
def feetCut : Cut where
  pc := 0xB15A
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (autoCells 5 1).all fun d => (known last.G b d.1).sub d.2
  after b := [pastBox b 0xB15D footRanges feetNew]

def stClear : Cells := stStroll ++ idle ++ clearMap
def lastClear : List Box :=
  [midBox (sorted ((0x0E, .set [5]) :: (0x26, .set [0]) :: (0x27, .set [0]) :: slotCells))
    (sorted ([(0x490, odds), (0x3EC, .set [0]), (0x3ED, .set [0]), (0x70B, .set [0]), (0x746, .set [0])] ++ clearMap))]
def headCutsC : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut last.G, clearHead), (.gate, masterCut, clearHead), (.must, autoAlt (autoCut last.G) clearBands, clearPast), (.must, feetCut, clearPast)]
def tailCutsC : List (Play.Kind × Cut × Follow) := [(.must, loadCutM, clearTail)]

def clearHeadHints : String := strollHeadHints ++ "track 1d\ntrack b5\ntrack ce\n" ++ trackAll (idle ++ clearMap)
def clearTailHints : String :=
  let h := gripTailHints ++ "\ntrack 490\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll clearMap
  h ++ moreReads clearMap (last.text ++ h)
def clearWatch : List UInt16 := clearHead.held ++ slots ++ [0x70B]

end Smb.Level.Surface.Home
