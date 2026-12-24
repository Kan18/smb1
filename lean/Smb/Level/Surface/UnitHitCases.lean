import Smb.Level.Surface.LateStep
import Smb.Level.Surface.PoleHold

/-!
# His collision by the pole, `$B15A` to `$B15D`, in `late`: the cases of its table

One case for each size and each band of heights. The block buffer is as `Site` says it (`mapC`), so no block is bumped, no coin taken and no pipe entered: the
collision writes `hitRanges` only, and never the map.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def span (a n : Nat) : VS := .set ((List.range n).map fun i => (a + i).toUInt8)

/-- The columns of a row that `Site` knows. -/
def columnsC (r : Nat) : List Nat := if r < 8 then [4, 5, 6, 7] else [4, 5, 6, 7, 8]
/-- The block buffer's columns 4 to 8, rows 0 to 12: bare or the pole's shaft above row 8 (not in column 8), the level's tiles below. -/
def mapC : Cells := (List.range 13).flatMap fun r => (columnsC r).map fun c =>
  ((0x500 + 16 * r + c).toUInt16, if r < 8 then .set [0, 0x24, 0x25] else .set [poleMap (0x500 + 16 * r + c).toUInt16])

/-- Small; big; big and crouching: `$754` and `$714`. -/
def sizesC : List (UInt8 × UInt8) := [(1, 0), (0, 0), (0, 4)]
def heights8 : List VS := [span 0 8, span 8 8, span 0x10 0x10, span 0x20 0x20, span 0x40 0x20, span 0x60 0x20, span 0x80 0x20, span 0xA0 0x15]
def hitPre (z : UInt8 × UInt8) (y : VS) : Cells := sorted (mapC ++ [(0x0E, .set [8]), (0xB5, .set [1]), (0x6D, .set [0x0C]), (0x86, span 0x40 0x33), (0xCE, y),
  (0x704, .set [0]), (0x70E, .set [0]), (0x716, .set [0]), (0x754, .set [z.1]), (0x714, .set [z.2])])
def hitCases (z : UInt8 × UInt8) : List (Cells × Cells) := heights8.map fun y => (hitPre z y, [])

/-- What the collision may write. -/
def hitRanges : List (UInt16 × UInt16) := [(0, 7), (0x0E, 0x0E), (0x1D, 0x1D), (0x33, 0x33), (0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86), (0x9F, 0x9F), (0xCE, 0xCE),
  (0xEB, 0xEB), (0xFC, 0xFC), (0xFF, 0xFF), (0x10F, 0x10F), (0x1EF, 0x1F7), (0x433, 0x433), (0x484, 0x484), (0x490, 0x490), (0x705, 0x705), (0x70F, 0x70F),
  (0x713, 0x713), (0x723, 0x723), (0x785, 0x785)]

def hexN (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
/-- The tile a probe finds is followed, with the cell it was read from, into the calls and out of them. -/
def hitR : String := frameHints ++
  String.join (["0", "1", "2", "3", "4", "5", "6", "7", "eb", "ce", "b5", "9f", "754", "714", "e", "1d", "86", "6d", "716", "704", "70e"].map fun s => "track " ++ s ++ "\n") ++
  String.join (mapC.map fun d => "track " ++ hexN d.1.toNat ++ "\n") ++
  String.join (["dc64", "e3e9", "e3e8", "e3ec", "e3f0"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n") ++
  "splita dc64 de00\nsplitcr 0 dc64 de00\nsplitcr 1 dc64 de00\nsplitcr 3 e41f e431\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\nsplita e41e e431\n"

end Smb.Level.Surface.Steer
