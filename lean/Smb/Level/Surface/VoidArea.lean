import Smb.Level.Surface.Last
import Smb.Level.Surface.BedCellsKits

/-!
# The map between the stairs and the pole, whatever he does: the area

`void` is `last` with more in its memory condition, so that one check of a frame says for every way he can be (in normal control, frozen, hurt, on the pole, dying) that it is kept:

* rows 0 to 2 of the block buffer are empty but for the pole, and so is `$0570` (row 7 of the columns 160, 192, 224);
* rows 8 to 10 hold nothing, a pipe, the stairs' tile, the pole, but for `$05AD`, where the castle has a brick;
* the loader is in one of the states 0 to 156 of `Map.own`, and rows 8 to 10 of the columns 190 to 195 are empty once it has drawn them (relation 7, by a `Sheet`);
* a block that he hits puts its tile back at the row and the column in `$3E4`, `$3E6` (or `$3E5`, `$3E7`), which are 0 as long as no block was hit. So a slot is at rest, or it holds a real block
  (relations 8 and 9): not in the rows 0 to 2, 8 and 9, in row 7 not in column 0, and in row 10 the castle's brick.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed

/-- Rows 0 to 2, and row 7 of column 0. -/
def sky : List (Nat × List Nat) := (List.range 3).flatMap (fun q => (List.range 16).map (fun c => (0x500 + 16 * q + c, if c = 6 then [0, 0x24, 0x25] else [0])) ++
  (List.range 16).map fun c => (0x5D0 + 16 * q + c, [0])) ++ [(0x570, [0])]
/-- The rows of a block. -/
def hits : List Nat := [0, 0x30, 0x40, 0x50, 0x60, 0x70, 0xA0, 0xB0, 0xC0]
def bounds : List (Nat × List Nat) := sky ++ (lowCells.filter (· != 0x5AD)).map (fun a => (a, poled a)) ++ [(0x3E4, hits), (0x3E5, hits)]
/-- Rows 8 to 10 of the columns 190 to 195. -/
def between : List Late := (List.range 6).flatMap fun m => [8, 9, 10].map fun r =>
  let a := (Map.place (190 + m) r).toNat
  ⟨a, drawnBy 184 (190 + m), 0, poled a⟩
def sheet : Sheet := ⟨Map.own, bounds, between, 0, 156⟩

def row (n b f y l : Nat) (v : List Nat × List Nat × List Nat × List Nat) : String :=
  "rel " ++ Bed.hex n ++ String.join ([(b, v.1), (f, v.2.1), (y, v.2.2.1), (l, v.2.2.2)].map fun d => " " ++ Bed.hex d.1 ++ "=" ++ ",".intercalate (d.2.map Bed.hex)) ++ "\n"
def lows : List Nat := List.range 16 ++ (List.range 16).map (0xD0 + ·)
def states : List Nat := [0, 1, 2, 0x11, 0x12]
/-- A slot at rest; a block; one in row 7; the castle's brick. -/
def cases : List (List Nat × List Nat × List Nat × List Nat) :=
  [([0], [0], hits, lows), (states, [0, 1], [0x30, 0x40, 0x50, 0x60, 0xB0, 0xC0], lows), (states, [0, 1], [0x70], lows.filter (· != 0)), (states, [0, 1], [0xA0], [0xD])]
def slots : String := String.join (cases.map (row 8 0x26 0x3EC 0x3E4 0x3E6)) ++ String.join (cases.map (row 9 0x27 0x3ED 0x3E5 0x3E7))

def base : Area := .ofText (noEnd (sheet.text lastText) ++ slots)
def void : Area := entriesFor base [tail1, tail2]

/-- `cellLoader`, with the cells of `between`. -/
def loader (cs : Cells) : String := ((cellLoader Map.mapHints cs).replace "track 584 5a8" "track 580 5a8\ntrack 65e 67f").replace "584-5a8" "580-5a8 65e-67f"

end Smb.Level.Surface.Void
