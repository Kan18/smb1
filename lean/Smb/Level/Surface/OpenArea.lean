import Smb.Level.Surface.BedCellsLoad
import Smb.Level.Surface.Last

/-!
# Areas in which rows 0 to 7 of the block buffer are known too

From the exit pipe on, all that can be hit is in row 7 of columns 168 to 171 (`struck`). So a block that bounces, or whose tile is to be put back, belongs to one of their cells, whenever
that is (`$3E4` to `$3E9`): the sheets do not say how long a bounce takes. The rest of rows 0 to 7 is empty before and after the loader has drawn the columns from 184 on, but for the
stairs and the pole.

The row (`$3E4`) and the column (`$3E6`) are bounded each by itself, with 0 for a block that was never hit. That allows row 0, and column 0 (`$0500`, `$0570`), too (`touched`).

* `openSoon`: up to call 84, as `cellSoon`. It is used from the exit pipe on.
* `openLast`: calls 73 to 156, as `cellLast`, but made from `last`: he may touch the pole.

Of the castle nothing is in the block buffer but the brick at `$05AD` (BedCellsArea.lean): its other tiles are below the bound from which on the loader keeps them.
-/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

/-! ## Data -/

/-- What a cell of a block can hold: nothing, the blank of a bounce, a brick, the block with a coin, the empty block. -/
def struck : List Nat := [0, 0x23, 0x51, 0xC0, 0xC4]
/-- The low bytes of the cells of row 0 above the blocks. -/
def columns : List Nat := [0, 8, 9, 0xA, 0xB]
/-- The row and the column of the last two blocks, and their tiles. -/
def blocks : List (Nat × List Nat) := [(0x3E4, [0, 0x70]), (0x3E5, [0, 0x70]), (0x3E6, columns), (0x3E7, columns), (0x3E8, struck), (0x3E9, struck)]
/-- The pole's tile in row `q`: the ball, and the shaft below it. -/
def poleTile (q : Nat) : Nat := if q = 0 then 0x24 else 0x25
/-- Cell `c` of row `q` in the first half. `old`: what the pole's column may hold besides the pole. -/
def first (old : List Nat) (q c : Nat) : List Nat := if c = 6 then old ++ [poleTile q] else if (q = 0 ∨ q = 7) ∧ c ∈ columns then struck else [0]
/-- The last column of the stairs, and the row of their top. -/
def stairEnd : Nat := 189
def stairTop : Nat := 3
/-- In the second half: the stairs, from column 184 (`c` = 8) to 189, in row 3 or below it. -/
def second (q c : Nat) : List Nat := if 8 ≤ c ∧ c ≤ 13 ∧ 15 ≤ q + c ∧ stairTop ≤ q then [0, 0x61] else [0]
/-- Rows 0 to 7. -/
def upper (old : List Nat) : List (Nat × List Nat) := (List.range 8).flatMap fun q => (List.range 16).map (fun c => (0x500 + 16 * q + c, first old q c)) ++
  (List.range 16).map fun c => (0x5D0 + 16 * q + c, second q c)
/-- Row 12 of columns 184 to 191, which are drawn while he is on the way. -/
def laterDeep : List Nat := (List.range 8).map (0x698 + ·)
/-- `Bed.boundsOf` without the blocks' rows, and with `laterDeep`. -/
def lower (tiles : Nat → List Nat) : List (Nat × List Nat) := (Bed.early ++ deep).map (·, [0x54]) ++ Bed.later.map (·, [0, 0x54]) ++ laterDeep.map (·, [0, 0x54]) ++ lowCells.map fun a => (a, tiles a)

/-- Rows 0 to 7 of the pole's column, which the loader draws in call 57. -/
def topCells : List Late := (List.range 8).map fun r => ⟨(Map.place 198 r).toNat, drawnBy 184 198, (Map.tile 198 r).toNat, [0]⟩

/-- The columns besides the pole's whose rows 8 to 10 are known once they are drawn: from the end of the stairs to the pole, and from there to the castle. The first three are drawn by call 32. -/
def bareCols : List Nat := [189, 190, 191]
def lastCols : List Nat := [190, 191, 192, 193, 194, 195, 201, 202, 203, 204]
def openCols : List Nat := stairEnd :: lastCols
/-- Column 221 is drawn over the end of the stairs, while he is still left of the pole. -/
def overStairs (tiles : Nat → List Nat) (a : Nat) : List Nat := if a ∈ [8, 9, 10].map (fun r => (Map.place stairEnd r).toNat) then [0, 0x61] else tiles a
def tileAt (c r : Nat) : Nat := if c = stairEnd then 0x61 else (Map.tile c r).toNat
/-- Rows 8 to 10 of the columns `cols`. -/
def lowRows (old : Nat → List Nat) (cols : List Nat) : List Late := cols.flatMap fun c => [8, 9, 10].map fun r =>
  let a := (Map.place c r).toNat
  ⟨a, drawnBy 184 c, tileAt c r, old a⟩

def soonSheet : Sheet := ⟨Map.own, lower poled ++ upper [0] ++ blocks, lateFloors ++ poleCells poled ++ lowRows poled openCols ++ topCells, 0, 84⟩
def lastSheet : Sheet := ⟨Map.own, lower (overStairs withBrick) ++ upper [] ++ blocks, lateFloors ++ poleCells poled ++ lowRows poled lastCols, 73, 156⟩

def soonBase : Area := .ofText (noEnd (soonSheet.text lastText))
def lastBase : Area := .ofText (noEnd (lastSheet.text lastText))
/-- `cellLoader`, with rows 8 to 10 of `openCols` and `more`, further cells as (first, last). -/
def poleLoaderOf (h : String) (cs : Cells) (more : List (String × String)) : String :=
  let cells := [("580", "5ac"), ("65d", "65f"), ("66d", "66f"), ("67d", "67f"), ("698", "69f")] ++ more
  let own := "f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 "
  let list := String.join (cells.map fun d => d.1 ++ "-" ++ d.2 ++ " ")
  cellLoader h cs ++ String.join (cells.map fun d => "track " ++ d.1 ++ " " ++ d.2 ++ "\n") ++ "reads 92b0 " ++ own ++ list ++ "688-68f\nreads 92c8 " ++ own ++ "341-362 " ++ list ++ "688-68f\n"
/-- With the pole's column. -/
def poleLoader (cs : Cells) : String := poleLoaderOf Map.mapHints cs [("506", "576")]

def openSoon : Area := entriesFor soonBase [Map.part1, Map.part2]
def openLast : Area := entriesFor lastBase [tail1, tail2]

end Smb.Level.Surface.Open
