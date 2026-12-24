import Smb.Level.Surface.StrollPole

/-!
# Sliding down the pole (`$0E` = 4) with the screen's left edge from `$B6B` to `$C49`: cells, tables and cuts

As `CastleSliding`, for more screens (`broad`; `screens` there begins at `$BD9`) and any size. `slipCases` is his routine from `$B0E9` to `$B15D` with `$723` one by one, and
`fallCases` how far he goes down in one frame, height by height. The frame follows the tiles of `farSky` too, which the walk behind the pole asks for.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The screen's left edge from `$B6B` to `$C49`; the right edge is 255 pixels further. -/
def broad : List Cells := [
  [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, .set (ups 0x6B 0xFF)), (0x71D, .set (ups 0x6A 0xFE))],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0C]), (0x71C, .set [0]), (0x71D, .set [0xFF])],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0D]), (0x71C, .set (ups 1 0x49)), (0x71D, .set (ups 0 0x48))]]

def slipPre (sc : Cells) (b : UInt8) (ys ls : List UInt8) : Cells :=
  setAll ([(0x1D, .set [3]), (0x33, .set [1]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [0x59]), (0xCE, .set ys), (0xB5, .set [1]), (0x490, .set [0xFD, 0xFF]),
    (0x70B, .set [0]), (0x723, .set ls), (0x74E, .set [1]), (0x754, .set [0, 1]), (0x714, .set [0, 4]), (0x70E, .set [0]), (0x704, .set [0]), (0x716, .set [0])] ++ sc ++ rowsFrom 0 ++ autoCells 4 b)
def slipPost (v : UInt8) : Cells :=
  [(0x0E, .set [4]), (0x723, .set [v + 1]), (0x789, .set [0]), (0x1D, .set [3]), (0x33, .set [1]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [0x59]), (0xB5, .set [1]),
    (0x490, .set [0xFF])]
/-- The heights with Down held for him, and those with nothing held. -/
def slipHeights : List (UInt8 × List UInt8) := [(4, ups 0x08 0x9D), (0, ups 0x9E 0xA1)]
def slipCases (g : UInt8 × List UInt8) (sc : Cells) : List (Cells × Cells) := counts.map fun v => (slipPre sc g.1 g.2 [v], slipPost v)
def fallCases (sc : Cells) : List (Cells × Cells) := heights.map fun y => (slipPre sc (button y) [y] counts, [(0xCE, .set (downTo y))])
def slipOk (l : List (Cells × Cells)) : Bool := last.casesOk holdHints 0xB0E9 0xB15D 0xF7 slideRanges l

/-! ## The frame -/

def farAt : List UInt16 := farSky.map (·.1)
def slipHead : Follow := { held := farAt ++ slidHead.held }
def slipTail : Follow := { held := farAt ++ slidTail.held, loose := slidTail.loose }
def stSlip (ys : List UInt8) : Cells := stSlid ys ++ farSky
def lastSlip : List Box :=
  [midBox (sorted ([(0x0E, .set [4]), (0x1D, .set [3]), (0xCE, .set heights), (0x26, .set [0]), (0x27, .set [0])] ++ flagSlot ++ slotCells))
    (sorted ([(0x3EC, .set [0]), (0x3ED, .set [0]), (0x70B, .set [0]), (0x746, .set [0]), (0x747, .set [0])] ++ slidMap ++ farSky))]
def headCutsSlip (b : UInt8) : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, slipHead), (.gate, timersCut, slipHead), (.must, slidCut last b, slipHead)]
def tailCutsSlip : List (Play.Kind × Cut × Follow) := [(.must, flagCut last, slipTail), (.must, loadCutM, slipTail)]
def slipHeadHints : String := slidHeadHints ++ trackAll farSky
def slipTailHints : String :=
  let h := gripTailHints ++ "\ntrack 14\ntrack 1b\ntrack 1d\ntrack ce\n" ++ trackAll idle ++ Map.markHints ++ colHints ++ trackAll (slidMap ++ farSky)
  h ++ moreReads (slidMap ++ farSky) (last.text ++ h)
def slipWatch : List UInt16 := slipHead.held ++ slots

end Smb.Level.Surface.Home
