import Smb.Level.Surface.BedArea
import Smb.Level.Surface.MapArea

/-!
# An area with cells of the block buffer that the loader draws in time

`Sheet` is the data: bounds for single cells, and cells (`Late`) that get their tile at a certain call of the loader. `Sheet.text` puts it into an area's text as bounds and as
relation 7, which has one row for each state of the loader (`own`). Nothing in it is of 1-1.

For 1-1 (`own` of MapData.lean, calls counted from the exit pipe), on top of `dryWalk` and `dryNear`:

* `walkSheet`: up to call 32, in which column 191 is drawn;
* `soonSheet`: up to call 84, before column 205 is drawn;
* `lastSheet`: calls 73 to 156, columns 202 to 222. Column 205 has a brick (`$52`) in row 10, at `$05AD`, too far to the right for him to reach.

All have floor in row 12 and, as in `Bed`, in row 11; no block that is being hit is in rows 8 to 12; and rows 8 to 10 have no tile that can be hit, but for that brick.
-/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- The cell `cell` is `tile` behind `calls` calls of the loader, and in `old` before that. -/
structure Late where
  cell : Nat
  calls : Nat
  tile : Nat
  old : List Nat

def Late.vals (l : Late) (i : Nat) : List Nat := if l.calls ≤ i then [l.tile] else l.old

structure Sheet where
  /-- The loader's own cells behind `i` calls. -/
  own : Nat → Cells
  bounds : List (Nat × List Nat)
  late : List Late
  lo : Nat
  hi : Nat

namespace Sheet
variable (S : Sheet)

def rowOf (i : Nat) : List (Nat × List Nat) :=
  ((S.own i).map fun d => (d.1.toNat, match d.2 with | .set v => v.map (·.toNat) | .top => List.range 256)) ++ S.late.map fun l => (l.cell, l.vals i)
def calls : List Nat := (List.range (S.hi + 1)).filter (S.lo ≤ ·)
def rowText (i : Nat) : String := " ".intercalate ("rel 7" :: (S.rowOf i).map fun d => hex d.1 ++ "=" ++ ",".intercalate (d.2.map hex))

/-- An area's text with it. -/
def text (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").map fun line => match line.splitOn " " with
    | "global" :: a :: _ => match S.bounds.find? fun d => hex d.1 == a with
      | some d => " ".intercalate ("global" :: a :: d.2.map hex)
      | none => line
    | "ext" :: a :: b :: "3,4" :: r => " ".intercalate ("ext" :: a :: b :: "3,4,7" :: r)
    | _ => line) ++ "\n" ++ "\n".intercalate (S.calls.map S.rowText) ++ "\n"

/-- The bounds and the states as cells. -/
def extra : Cells := S.bounds.map fun d => (d.1.toUInt16, .set (d.2.map Nat.toUInt8))
def stateOf (i : Nat) : Cells := (S.rowOf i).foldl (init := []) fun l d => Cells.set l d.1.toUInt16 (.set (d.2.map Nat.toUInt8))
def states : List Cells := (S.calls.map S.stateOf).reverse
end Sheet

/-- The cells that row `r` of column `c` has in the block buffer, and the call that draws it when `first` is the next column in state 0. -/
def drawnBy (first c : Nat) : Nat := 4 * (c - first) + 1

/-! ## 1-1 -/

/-- Rows 8 to 10 of the block buffer. -/
def lowCells : List Nat := (List.range 0x30).map (0x580 + ·) ++ (List.range 0x30).map (0x650 + ·)
/-- Row 12 of the columns that are drawn when he comes out of the exit pipe. -/
def deep : List Nat := (List.range 16).map (0x5C0 + ·) ++ (List.range 8).map (0x690 + ·)
/-- The rows of a block that is being hit. -/
def highRows : List Nat := (List.range 8).map (16 * ·)

def boundsOf (tiles : Nat → List Nat) : List (Nat × List Nat) :=
  (early ++ deep).map (·, [0x54]) ++ later.map (·, [0, 0x54]) ++ lowCells.map (fun a => (a, tiles a)) ++ [(0x3E4, highRows), (0x3E5, highRows)]

def lateFloors : List Late := (List.range 8).map fun m => ⟨0x688 + m, drawnBy 184 (184 + m), 0x54, [0]⟩
/-- Rows 8 to 10 of columns 196 to 200. -/
def poleCells (old : Nat → List Nat) : List Late := (List.range 5).flatMap fun m => [8, 9, 10].map fun r =>
  let a := (Map.place (196 + m) r).toNat
  ⟨a, drawnBy 184 (196 + m), (Map.tile (196 + m) r).toNat, old a⟩

/-- The tiles before the pole is loaded. -/
def plain (_ : Nat) : List Nat := [0, 0x12, 0x13, 0x14, 0x15, 0x61]
/-- `Map.calm`, in ascending order as the parser has it. -/
def poled (a : Nat) : List Nat := [0, 0x12, 0x13, 0x14, 0x15] ++ (if a < 0x600 && a % 16 == 6 then [0x25] else []) ++ [0x61]
def withBrick (a : Nat) : List Nat := [0, 0x12, 0x13, 0x14, 0x15] ++ (if a < 0x600 && a % 16 == 6 then [0x25] else []) ++ (if a = 0x5AD then [0x52] else []) ++ [0x61]

def walkSheet : Sheet := ⟨Map.own, boundsOf plain, lateFloors, 0, 32⟩
def soonSheet : Sheet := ⟨Map.own, boundsOf poled, lateFloors ++ poleCells poled, 0, 84⟩
def lastSheet : Sheet := ⟨Map.own, boundsOf withBrick, lateFloors ++ poleCells poled, 73, 156⟩

/-- An area with the loader's entries for the cases `cs`. -/
def entriesFor (A : Area) (cs : List Cells) : Area :=
  { A with ext := A.ext.map fun q => { q with entries := q.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } } }
def noEnd (s : String) : String := s ++ "\nlistend FF E0\n"

def cellWalk : Area := .ofText (walkSheet.text (Due.dryText walkText))
def soonBase : Area := .ofText (noEnd (soonSheet.text (Due.dryText nearText)))
def lastBase : Area := .ofText (noEnd (lastSheet.text (Due.dryText nearText)))
/-- The loader is in page `$C` or before it, or in page `$D` before column 223. -/
def tail1 : Cells := [(0x725, .set ((List.range 13).map Nat.toUInt8))]
def tail2 : Cells := [(0x725, .set [13]), (0x726, .set ((List.range 15).map Nat.toUInt8))]
def cellSoon : Area := entriesFor soonBase [Map.part1, Map.part2]
def cellLast : Area := entriesFor lastBase [tail1, tail2]

/-- The loader's hints, with the cells of relation 7. -/
def cellLoader (s : String) (cs : Cells) : String := bedLoader s ++ Map.cellsText cs ++ "track 584 5a8\n" ++
  "reads 92b0 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 584-5a8 688-68f\n" ++
  "reads 92c8 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362 584-5a8 688-68f\n"

end Smb.Level.Surface.Bed
