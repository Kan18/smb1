import Smb.Level.Surface.ArcCells

/-!
# On his way up over the last stairs: the checks' data

In the columns 187 to 190, rows 1 to 10, there is never a brick or a block: nothing, the stairs' tile, or in the lower rows a pipe's (`lintelTiles`). So whatever his size, his head breaks nothing there. A brick
leaves `$9F` = `$FE`, which is faster upwards only for one who rises by less than a pixel a frame (`$FF`), so that is the only speed to look at. `lintelOk`: from `$B15A` to `$B15D` at pixel 3000 to 3039,
`$CE` from `$30` to `$AF`, `$9F` = `$FF`: behind the collision `$9F` is `$FF`, or 1 (his head), or 0 (then he has landed in the same frame, as is possible 4 pixels below a row). The checks are in `LintelA`,
`LintelB` and `LintelC`, one for each of `pixelsA` to `pixelsC`.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (span hexN)

/-! ## The numbers of 1-1 -/

/-- The columns that he can touch from pixel 3000 to 3039. -/
def lintelCols : List Nat := [187, 188, 189, 190]
def lintelRows : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
/-- What the cell in row `q` of column `c` can hold: the stairs' tile, and in rows 8 to 10 a pipe's. -/
def lintelTiles (q c : Nat) : List UInt8 := if 8 ≤ q then [0, 0x12, 0x13, 0x14, 0x15, 0x61] else if c = 190 then [0] else [0, 0x61]
/-- Pixels 3000 to 3039, by their low bytes on page `$0B`. -/
def pixelsA : VS := span 0xB8 8
def pixelsB : VS := span 0xC0 0x10
def pixelsC : VS := span 0xD0 0x10

/-! ## The checks -/

def lintelMap : List (UInt16 × List UInt8) := lintelRows.flatMap fun q => lintelCols.map fun c => (cell q c, lintelTiles q c)
def lintelCells : List UInt16 := lintelMap.map (·.1)
/-- With a landing's cells. -/
def lintelW : List (UInt16 × UInt16) := [(0, 7), (0x1D, 0x1D), (0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86), (0x9F, 0x9F), (0xCE, 0xCE), (0xEB, 0xEB), (0xFC, 0xFF), (0x1E0, 0x1F7), (0x433, 0x433), (0x484, 0x484),
  (0x490, 0x490), (0x785, 0x785)]
def lintelBands : List VS := (List.range 16).map fun i => span (0x30 + 8 * i) 8
def lintelPre (x y : VS) : Cells := sorted ([(0x6D, .set [0x0B]), (0x86, x)] ++ lintelMap.map (fun d => (d.1, .set d.2)) ++
  [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x9F, .set [0xFF]), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])])
def lintelR : String := frameHints ++
  String.join ((["0", "1", "2", "3", "4", "5", "6", "7", "eb", "ce", "b5", "9f", "754", "714", "e", "1d", "86", "6d", "704"] ++ lintelCells.map fun a => hexN a.toNat).map fun s => "track " ++ s ++ "\n") ++
  String.join (["dc64", "e3e9", "e3e8", "e3ec", "e3f0"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n") ++
  "splita dc64 de00\nsplitcr 0 dc64 de00\nsplitcr 1 dc64 de00\nsplitcr 3 e41f e431\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\nsplita e41e e431\npsplita 9be1\nreads 9be1 0-7ff\n"
def lintelOk (x : VS) : Bool := late.casesOk lintelR 0xB15A 0xB15D 0xF7 lintelW (lintelBands.map fun y => (lintelPre x y, [(0x9F, .set [0xFF, 0, 1])]))
end Smb.Level.Surface.Arcs
