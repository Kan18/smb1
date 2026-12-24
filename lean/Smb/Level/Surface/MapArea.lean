import Smb.Level.Surface.MapData
import Smb.Level.Surface.NearKit

/-!
# `near` from the exit pipe on, with the map around the pole, while column 205 is not drawn

`mapped` is `near` with more in its memory condition, so that every check of a frame in it says that the map is kept:

* relation 7: the loader's cells and the 27 needed cells of rows 8 to 10 of the block buffer are those of one of the states `state 0` to `state 84`;
* rows 8 to 10 of the block buffer hold only tiles that cannot be hit (`calm`), and the two blocks that are being hit are not in them.

Rows 11 and 12, the floor, are left out: the floor's tile `$54` is one that can be hit from below, and nothing here says that his head is above it.

Column 205 is left out because it has a brick (`$52`) in row 10, which could be hit as far as this condition knows. So the loader is called
only in the columns up to 204 (`part1`, `part2`), which follows from how far ahead of the screen it is.
-/
namespace Smb.Level.Surface.Map
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- The rows of a block that is being hit: not 8 to 10. -/
def hitRows : List Nat := [0, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xB0, 0xC0]
/-- The tiles of rows 8 to 10 from column 160 to 204: nothing, a pipe and the blocks of the stairs; the pole in column 198. -/
def calm (a : Nat) : List Nat := [0, 0x12, 0x13, 0x14, 0x15, 0x61] ++ if a < 0x600 && a % 16 == 6 then [0x25] else []
def lowRows (a : Nat) : Bool := (decide (0x580 ≤ a) && decide (a < 0x5B0)) || (decide (0x650 ≤ a) && decide (a < 0x680))

/-- The last state of relation 7. -/
def lastState : Nat := 84
def vals (l : List Nat) : String := ",".intercalate (l.map hex)
/-- The needed cells in rows 8 to 10. -/
def upper : List UInt16 := ((tiles final).map (·.1)).filter fun a => a < 0x5B0
/-- One row of relation 7. A cell of a column that is not drawn yet has some calm tile. -/
def row (i : Nat) : String :=
  let l := state i
  " ".intercalate ("rel 7" :: ((own i).map (·.1) ++ upper).map fun a =>
    hex a.toNat ++ "=" ++ match cellVS l a with
      | some (.set v) => vals (v.map (·.toNat))
      | _ => vals (calm a.toNat))

/-- `nearText`, with what is said above put in its place. -/
def mapText : String :=
  "\n".intercalate ((nearText.splitOn "\n").map fun line => match line.splitOn " " with
    | "global" :: a :: _ =>
      let n := (List.range 0x800).find? fun n => hex n == a
      match n with
      | some n => if lowRows n then " ".intercalate ("global" :: a :: (calm n).map hex)
          else if n == 0x3E4 || n == 0x3E5 then " ".intercalate ("global" :: a :: hitRows.map hex) else line
      | none => line
    | "ext" :: a :: b :: "3,4" :: r => " ".intercalate ("ext" :: a :: b :: "3,4,7" :: r)
    | "listend" :: _ => "listend FF E0"
    | _ => line) ++ "\n" ++ "\n".intercalate ((List.range (lastState + 1)).map row) ++ "\n"

/-- The loader is called in page `$B` or before it, or in page `$C` before column 205. -/
def part1 : Cells := [(0x725, .set ((List.range 12).map Nat.toUInt8))]
def part2 : Cells := [(0x725, .set [12]), (0x726, .set ((List.range 13).map Nat.toUInt8))]

def base : Area := .ofText mapText
/-- `base` with the loader's entries for the cases `cs`. -/
def withEntries (cs : List Cells) : Area :=
  { base with ext := base.ext.map fun q => { q with entries := q.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } } }
def mapped : Area := withEntries [part1, part2]

def cellsText (cs : Cells) : String := String.join (cs.map fun d => match d.2 with
  | .set v => "cell " ++ hex d.1.toNat ++ " " ++ " ".intercalate (v.map fun u => hex u.toNat) ++ "\n"
  | .top => "")
/-- The hints of the loader's own check, for one case. -/
def mapLoader (cs : Cells) : String := mapHints.replace "forkrel 92b0 3\n" "forkrel 92b0 7\nforkrel 92b0 3\n" ++ cellsText cs ++
  "reads 92b0 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 584-5c8\n" ++
  "reads 92c8 f-14 e7 e8 6a0 71f 725 726 727 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340 341-362 584-5c8\n"

/-- **The map**: the loader and the needed cells of rows 8 to 10 are in one of the states. -/
def Mapped (r : Ram) : Prop := ∃ i ≤ lastState, ∀ d ∈ own i ++ (tiles i).filter (·.1 < 0x5B0), d.2.mem (r d.1) = true

/-- The row of the tile that was read stays in the bands 0 to 7, 8 to 10, 11 and 12, up to the store at `$BD4B`. -/
def bandHints : String := "\nsplitcb 2 e41f e431 70 80 b0\nsplitcb 2 dcc4 dcf6 70 80 b0\nsplitcb 2 df8f dfb8 70 80 b0\nsplitcb 2 bced bd50 70 80 b0\nsplitcb 2 8a6b 8a6b 70 80 b0\nsplitcb 2 8642 8642 70 80 b0\n"

end Smb.Level.Surface.Map
