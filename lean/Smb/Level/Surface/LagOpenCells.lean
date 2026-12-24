import Smb.Level.Surface.ArcCells

/-!
# Between the stairs and the pole's columns: the tables, at every height

`Arcs.hillOk` for the heights that `ArcHills` leaves out: `$CE` from `$80` to `$AF` (`heightB 5` to `heightB 7`), at the pixels 3040 to 3135. `floorOk`: from `$B0` to `$B4`, with the floor (tile `$54`) in row 11 and nothing
in the rows 7 to 10. Everywhere the collision leaves his place and his speed `$57` alone: they are not among the cells it may write.
-/
namespace Smb.Level.Surface.Arcs
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Steer (span hexN)

/-- Pixels 3040 to 3058, 3072 to 3135; and 3059 to 3071, where his sides are in two pages, one by one. -/
def openFlat (rows : List Nat) : List Zone := [⟨11, 0xE0, 0x13, rows⟩, ⟨12, 0, 0x40, rows⟩]
def openEdge (rows : List Nat) : List Zone := (List.range 13).map fun k => ⟨11, 0xF3 + k, 1, rows⟩

def lowRows : List Nat := [7, 8, 9, 10]
def floorC (z : Zone) : Cells := z.columns.map fun c => (cell 11 c, .set [0x54])
def floorPre (z : Zone) (y : VS) : Cells := sorted (z.place ++ z.map ++ floorC z ++
  [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])])
/-- What a landing writes; not `$57`, `$6D`, `$86`, `$400`, and not his other speed cells. -/
def floorW : List (UInt16 × UInt16) := [(0, 7), (0x1D, 0x1D), (0x9F, 0x9F), (0xCE, 0xCE), (0xEB, 0xEB), (0xFF, 0xFF), (0x1EF, 0x1F7), (0x433, 0x433), (0x484, 0x484), (0x490, 0x490)]
def floorR (z : Zone) : String := hillR z ++ String.join ((floorC z).map fun d => "track " ++ hexN d.1.toNat ++ "\n") ++ "reads dee8 0-1 b e\n"
def floorV : List VS := (List.range 5).map fun k => span (0xB0 + k) 1
def floorOk (z : Zone) : Bool := late.casesOk (floorR z) 0xB15A 0xB15D 0xF7 floorW (floorV.map fun y => (floorPre z y, [(0x0E, .set [8])]))
end Smb.Level.Surface.Arcs
