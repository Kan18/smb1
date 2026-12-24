import Smb.Level.Surface.UnitHit

/-!
# Where there is nothing to land on: the tables

`Hills r`: rows 0 to 2 of the block buffer are empty in columns 179 to 196, and rows 0 to 7 in columns 190 to 196; column 189 has nothing or the stairs' tile. With `$CE` below `$30` his feet are in rows 0 to 2,
and from pixel 3037 on, with `$CE` below `$80`, they are in rows 3 to 7 right of column 189. So the collision does not land him, and leaves his height, his speed and his place; at pixel 3037 the
stairs' last wall may push him.

`flatA`, `edgeA` with `heightsA`: from pixel 2867 to 3135, `$CE` below `$30`. `wallB`, `flatB`, `edgeB` with `heightB`: from pixel 3037 to 3135, `$CE` from `$30` to `$7F`.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (span hexN)

/-- The cell in row `q` of the level's column `c`, for the columns 176 to 207. -/
def cell (q c : Nat) : UInt16 := (if c < 192 then 0x5D0 + 16 * q + (c - 176) else 0x500 + 16 * q + (c - 192)).toUInt16

/-- Pixels `x` to `x + n - 1` of the page `g`, and the rows that matter. -/
structure Zone where
  g : Nat
  x : Nat
  n : Nat
  rows : List Nat

/-- The columns that he can touch there. -/
def Zone.columns (z : Zone) : List Nat := (List.range 19).map (179 + ·) |>.filter fun c => decide ((256 * z.g + z.x + 2) / 16 ≤ c ∧ c ≤ (256 * z.g + z.x + z.n - 1 + 13) / 16)
def Zone.map (z : Zone) : Cells := z.rows.flatMap fun q => z.columns.map fun c => (cell q c, .set (if c = 189 ∧ 3 ≤ q then [0, 0x61] else [0]))
def Zone.place (z : Zone) : Cells := [(0x6D, .set [z.g.toUInt8]), (0x86, span z.x z.n)]

/-- The collision's scratch, `$1D` and `$490`. -/
def thinW : List (UInt16 × UInt16) := [(0, 7), (0x1D, 0x1D), (0xEB, 0xEB), (0x490, 0x490), (0x1EF, 0x1F7)]
def hillW : List (UInt16 × UInt16) := [(0, 7), (0x1D, 0x1D), (0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86), (0xEB, 0xEB), (0xFF, 0xFF), (0x490, 0x490), (0x785, 0x785), (0x1EF, 0x1F7)]
def hillPre (z : Zone) (y : VS) : Cells := sorted (z.place ++ z.map ++
  [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])])
def hillR (z : Zone) : String := frameHints ++
  String.join ((["0", "1", "2", "3", "4", "5", "6", "7", "eb", "ce", "b5", "754", "714", "e", "1d", "86", "6d", "704"] ++ z.map.map fun d => hexN d.1.toNat).map fun s => "track " ++ s ++ "\n") ++
  String.join (["dc64", "e3e9", "e3e8", "e3ec", "e3f0"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n") ++
  "splita dc64 de00\nsplitcr 0 dc64 de00\nsplitcr 1 dc64 de00\nsplitcr 3 e41f e431\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\nsplita e41e e431\npsplita 9be1\nreads 9be1 0-7ff\n"
/-- Where there is nothing at all: the collision writes its scratch, `$1D` and `$490`. -/
def hillOk (z : Zone) (ys : List VS) : Bool := late.casesOk (hillR z) 0xB15A 0xB15D 0xF7 thinW (ys.map fun y => (hillPre z y, [(0x1D, .set [1, 2])]))
/-- At pixel 3037 his left side is in the stairs' last wall: it may push him by a pixel. -/
def wallOk (z : Zone) (ys : List VS) : Bool :=
  late.casesOk (hillR z) 0xB15A 0xB15D 0xF7 hillW (ys.map fun y => (hillPre z y, [(0x1D, .set [1, 2]), (0x6D, .set [0x0B]), (0x86, .set [0xDD, 0xDE])]))

def heightsA : List VS := [span 0 8, span 8 8, span 0x10 0x10, span 0x20 0x10]
def rowsA : List Nat := [0, 1, 2]
/-- The heights `$30 + 16 i` to `$3F + 16 i`, and the rows that he can touch there. -/
def heightB (i : Nat) : VS := span (0x30 + 16 * i) 16
def rowsB (i : Nat) : List Nat := [i + 1, i + 2, i + 3]
/-- Pixels 2867 to 3135. Where his sides are in two pages, one by one. -/
def flatA : List Zone := [⟨11, 0x33, 0x2D, rowsA⟩, ⟨11, 0x60, 0x30, rowsA⟩, ⟨11, 0x90, 0x30, rowsA⟩, ⟨11, 0xC0, 0x20, rowsA⟩, ⟨11, 0xE0, 0x13, rowsA⟩, ⟨12, 0, 0x40, rowsA⟩]
def edgeA : List Zone := (List.range 13).map fun k => ⟨11, 0xF3 + k, 1, rowsA⟩
/-- Pixel 3037; pixels 3038 to 3135. -/
def wallB (i : Nat) : Zone := ⟨11, 0xDD, 1, rowsB i⟩
def flatB (i : Nat) : List Zone := [⟨11, 0xDE, 2, rowsB i⟩, ⟨11, 0xE0, 0x13, rowsB i⟩, ⟨12, 0, 0x40, rowsB i⟩]
def edgeB (i : Nat) : List Zone := (List.range 13).map fun k => ⟨11, 0xF3 + k, 1, rowsB i⟩

end Smb.Level.Surface.Arcs
