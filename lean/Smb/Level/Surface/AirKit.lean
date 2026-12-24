import Smb.Level.Surface.UnitHit

/-!
# In the open, low down: the checks' data

See `OpenAir`. `openOk p ys`: from `$B15A` to `$B15D` with his place and the map as in `p` and `$CE` in one of `ys`, the collision writes `openW` only, and `$1D` is 1 or 2 behind it.
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Level.Surface.Soon

/-- Rows 7 to 10 of the columns 192 to 197. -/
def openRight : List UInt16 := [7, 8, 9, 10].flatMap fun r => (List.range 6).map fun k => (0x500 + 16 * r + k : Nat).toUInt16
/-- Rows 7 to 10 of the columns 190, 191 and 192. -/
def openLeft : List UInt16 := [7, 8, 9, 10].flatMap fun r => [(0x5D0 + 16 * r + 14 : Nat).toUInt16, (0x5D0 + 16 * r + 15 : Nat).toUInt16, (0x500 + 16 * r : Nat).toUInt16]
/-- The pole beside him: rows 7 to 9 of the columns 197 and 198. -/
def openPole : Cells := [(0x575, .set [0]), (0x585, .set [0]), (0x595, .set [0]), (0x576, .set [0, 0x24, 0x25]), (0x586, .set [0x25]), (0x596, .set [0x25])]
/-- All that the collision writes there. -/
def openW : List (UInt16 × UInt16) := [(0, 7), (0x1D, 0x1D), (0xEB, 0xEB), (0x490, 0x490), (0x1EF, 0x1F7)]
def leftAt (x : VS) : Cells := [(0x6D, .set [0x0B]), (0x86, x)] ++ openLeft.map (·, .set [0])
def rightAt (x : VS) : Cells := [(0x6D, .set [0x0C]), (0x86, x)] ++ openRight.map (·, .set [0])
def poleAt (x : VS) : Cells := [(0x6D, .set [0x0C]), (0x86, x)] ++ openPole
def openBands : List VS := [span 0x97 1, span 0x98 8, span 0xA0 8, span 0xA8 8]
def poleBands : List VS := [span 0x97 1, span 0x98 8]
def openPre (p : Cells) (y : VS) : Cells := sorted (p ++ [(0x0E, .set [8]), (0xB5, .set [1]), (0x1D, .set [0, 1, 2]), (0xCE, y), (0x704, .set [0]), (0x754, .set [0, 1]), (0x714, .set [0, 4])])
def openCases (p : Cells) (ys : List VS) : List (Cells × Cells) := ys.map fun y => (openPre p y, [(0x1D, .set [1, 2])])
def openR : String := frameHints ++
  String.join ((["0", "1", "2", "3", "4", "5", "6", "7", "eb", "ce", "b5", "754", "714", "e", "1d", "86", "6d", "704"] ++ (openLeft ++ openRight ++ [0x576, 0x586, 0x596]).map fun (a : UInt16) => hexN a.toNat).map fun s => "track " ++ s ++ "\n") ++
  String.join (["dc64", "9be1", "e3e9", "e3e8", "e3ec", "e3f0"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n") ++
  "splita dc64 de00\nsplitcr 0 dc64 de00\nsplitcr 1 dc64 de00\nsplitcr 3 e41f e431\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\nsplita e41e e431\n"
def openOk (p : Cells) (ys : List VS) : Bool := late.casesOk openR 0xB15A 0xB15D 0xF7 openW (openCases p ys)

/-- The pixels 3059 to 3071, where some of his probes are on the next page: one by one. -/
def edgePixels : List VS := (List.range 13).map fun k => span (0xF3 + k) 1
def polePixels : List VS := (List.range 3).map fun k => span (0x53 + k) 1
end Smb.Level.Surface.Steer
