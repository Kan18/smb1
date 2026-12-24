import Smb.Level.Surface.StrollClear
import Smb.Level.Surface.CastleSliding

/-!
# On the pole with `$0E` = 5 at any height: cells, tables and cuts

`CastleHold` has the heights `$9E` to `$A4`, which are those behind a low grab. From a grab high up the slide ends higher: the flag is down before he is. Here he is anywhere
from `$45` to `$A4`, of any size, and the screen's left edge is anywhere from `$B80` to `$C49`.

His routine and the collision are apart, so that the heights go in as sets: `clingCases` is his routine (`$B0E9` to `$B15A`) but for `$CE`, `heightCases` says for each height
that `$CE` stays, and `poleFeet` is the collision (`$B15A` to `$B15D`), which does not write `$CE` in the air.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The screen's left edge from `$B80` to `$C49`; the right edge is 255 pixels further. -/
def shots : List Cells := [
  [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, .set (ups 0x80 0xFF)), (0x71D, .set (ups 0x7F 0xFE))],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0C]), (0x71C, .set [0]), (0x71D, .set [0xFF])],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0D]), (0x71C, .set (ups 1 0x49)), (0x71D, .set (ups 0 0x48))]]

/-- What is known of him on the pole at any place: at rest, the scroll locked, and what the level says once and for all. -/
def clingBody : Cells := [(0x1D, .set [3]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0xB5, .set [1]), (0x490, .set [0xFD, 0xFF]), (0x70B, .set [0]),
  (0x723, .set locks), (0x74E, .set [1]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])]
def clingPre (sc : Cells) (p : UInt8 × UInt8) (ys ts : List UInt8) : Cells :=
  setAll (clingBody ++ [(0x33, .set [p.2]), (0x86, .set [p.1]), (0xCE, .set ys), (0x789, .set ts)] ++ sc ++ autoCells 5 1)
/-- Behind his routine. -/
def clingPost (x f : UInt8) : Cells :=
  [(0x1D, .set [3]), (0x33, .set [f]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [x]), (0xB5, .set [1]), (0x9F, .set [0]), (0x433, .set [0]), (0x3A1, .set [0])]
def highUps : List (List UInt8) := [ups 0x45 0x7F, ups 0x80 0xA4]
def staysCases : List (Cells × Cells) := shots.flatMap fun sc => spots.flatMap fun p => highUps.map fun ys => (clingPre sc p ys waits24, clingPost p.1 p.2)
def goesCases : List (Cells × Cells) := shots.flatMap fun sc => spots.flatMap fun p => highUps.map fun ys => (clingPre sc p ys [0], (0x789, .set [0x18]) :: clingPost (onward p.1) 2)
/-- `$CE` stays, at each height, wherever he is on the pole. -/
def heightCases : List (Cells × Cells) := (ups 0x45 0xA4).map fun y =>
  (setAll (clingBody ++ [(0x33, .set [1, 2]), (0x86, .set [0x59, 0x67]), (0xCE, .set [y]), (0x789, .set ticks)] ++ autoCells 5 1), [(0xCE, .set [y])])

/-- `PlayerEndLevel` calls his routine with S = `$F5`: the stack is written two cells further down than in `poleRanges`. -/
def goesRanges : List (UInt16 × UInt16) := (3, 3) :: (0x1ED, 0x1F5) :: poleRanges.filter (·.1 != 0x1EF)
/-- `$789` is left alone as long as it is not 0. -/
def staysRanges : List (UInt16 × UInt16) := goesRanges.filter (·.1 != 0x789)

/-! ## The collision -/

def poleFeetPre (sc : Cells) (x f : UInt8) (ys : List UInt8) : Cells :=
  setAll ([(0x33, .set [f]), (0x86, .set [x]), (0xCE, .set ys), (0x9F, .set [0]), (0x433, .set [0])] ++ clingBody ++ sc ++ clearMap ++ autoCells 5 1)
def stillOn (x f : UInt8) : Cells :=
  [(0x0E, .set [5]), (0x1D, .set [3]), (0x33, .set [f]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [x]), (0xB5, .set [1]), (0x490, .set [0xFF])]
def lowerAir : List (List UInt8) := [ups 0x45 0x7F, ups 0x80 0x9F]
def poleAirCases : List (Cells × Cells) := shots.flatMap fun sc => spots.flatMap fun p => lowerAir.map fun ys => (poleFeetPre sc p.1 p.2 ys, stillOn p.1 p.2)
def poleBlockCases : List (Cells × Cells) := shots.flatMap fun sc => spots.map fun p => (poleFeetPre sc p.1 p.2 (ups 0xA0 0xA4), (0xCE, .set [0xA0]) :: stillOn p.1 p.2)
/-- Off the pole, over the block or on it. Here his place and his speed are left alone too. -/
def offAirCases : List (Cells × Cells) := shots.flatMap fun sc => lowerAir.map fun ys => (poleFeetPre sc 0x6B 2 ys, openAir)
def offBlockCases : List (Cells × Cells) := shots.map fun sc => (poleFeetPre sc 0x6B 2 (ups 0xA0 0xA4), stoodAt 0xA0)
def poleFeetHints : String := holdHints ++ trackAll clearMap
/-- In the air `$CE`, `$9F` and `$433` are left alone. -/
def poleAirRanges : List (UInt16 × UInt16) := (0x33, 0x33) :: (0x57, 0x57) :: (0x6D, 0x6D) :: (0x86, 0x86) :: (0x705, 0x705) :: (0x0E, 0x0E) :: (0xB5, 0xB5) :: stayRanges
def poleFeetRanges : List (UInt16 × UInt16) := (0xCE, 0xCE) :: (0x9F, 0x9F) :: (0x433, 0x433) :: poleAirRanges

/-! ## The cuts of a frame -/

/-- What the frame follows besides `clearHead`: the lock of the scroll. On the block he is above `$AE`, where `PlayerEndLevel` would take it off. -/
def poleHead5 : Follow := { held := 0x723 :: clearHead.held }
def polePast5 : Follow := { held := 0x723 :: clearPast.held }
def clingNew : Cells := [(0x1D, .set [3]), (0xCE, .set (ups 0x45 0xA4)), (0xB5, .set [1])]
def clingCut : Cut where
  pc := 0xB0E9
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (autoCells 5 1).all fun d => (known last.G b d.1).sub d.2
  after b := [pastBox b 0xB15A goesRanges clingNew]
def poleFeetNew : Cells := [(0x0E, .set [5]), (0x1D, .set [0, 2, 3]), (0xCE, .set (ups 0x45 0xA0)), (0xB5, .set [1]), (0x490, odds)]
def poleFeetCut : Cut where
  pc := 0xB15A
  pre b := b.s == 0xF5 && b.p.sub (.set flags) && low b && (autoCells 5 1).all fun d => (known last.G b d.1).sub d.2
  after b := [pastBox b 0xB15D poleFeetRanges poleFeetNew]
def headCuts5 : List (Play.Kind × Cut × Follow) :=
  [(.must, pauseCut last.G, poleHead5), (.gate, masterCut, poleHead5), (.must, clingCut, polePast5), (.must, poleFeetCut, polePast5)]
def poleWatch5 : List UInt16 := poleHead5.held ++ slots ++ [0x70B]
def poleHeadHints5 : String := clearHeadHints ++ "track 723\n"

end Smb.Level.Surface.Home
