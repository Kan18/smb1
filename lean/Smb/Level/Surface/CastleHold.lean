import Smb.Level.Surface.CastlePole

/-!
# On the pole at the end of the level: the cells of his routine

The cases for the tables of `CastleHoldA`-`CastleHoldC`: his routine from `$B0E9` to `$B15D` with the pole's columns of the block buffer given, so that the solver
runs the collision with the pole too and says where he is afterwards. Routine 5 gets to `$B0E9` by a `jsr`, with the stack pointer at `$F5`; routine 4 by
a `jmp`, with `$F7`.

The hints keep the calls apart: an instance of a routine of the collision is named by A and Y too, and its entry knows all of RAM
(`reads F 0-7ff`; the area's text leaves the block buffer out there).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-! ## The pole in the block buffer -/

/-- The tile in column `c` (4 to 8) and row `r` of the first half of the buffer: the pole stands in column 6 on a block, and the ground is in rows 11 and 12. -/
def poleTile (c r : Nat) : UInt8 := if r ≥ 11 then 0x54 else if c = 6 then (if r = 10 then 0x61 else if r = 0 then 0x24 else 0x25) else 0
def rowsFrom (n : Nat) : Cells := (List.range (13 - n)).flatMap fun r => [4, 5, 6, 7, 8].map fun c => ((0x500 + 16 * (r + n) + c).toUInt16, VS.set [poleTile c (r + n)])
/-- All that is read at `$9E` or lower: rows 8 to 12, which the loader's list (`Map.state`) knows. -/
def poleMap : Cells := rowsFrom 8

def hexOf (n : Nat) : String := String.ofList (Nat.toDigits 16 n)
def holdCalls : List String := ["b0e9", "b329", "b450", "af93", "f1f6", "f26d", "f180", "f1d7", "f12a", "f171", "e29c", "dc64", "e3e9", "9be1", "e3e8", "dec4",
  "dee8", "dee9", "e3ec", "e3f0"]
def holdHints : String := poleHints ++
  String.join (["1", "2", "3", "4", "5", "6", "eb", "ce", "b5", "9f", "433", "416", "754", "714", "e", "3ad", "3b8", "716", "704", "70e", "499", "45"].map
    fun s => "track " ++ s ++ "\n") ++
  String.join ((rowsFrom 0).map fun d => "track " ++ hexOf d.1.toNat ++ "\n") ++
  String.join (holdCalls.map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n")

def setAll (l : Cells) : Cells := l.foldl (fun l d => Cells.set l d.1 d.2) []

theorem fit_setAll {l : Cells} {r : Ram} (h : ∀ d ∈ l, d.2.mem (r d.1) = true) : ∀ d ∈ setAll l, d.2.mem (r d.1) = true := fun d hd =>
  (mem_sets hd).elim (h d) fun h => absurd h List.not_mem_nil

/-- `$754` and `$714`: small, big, or big and crouching. -/
def sizes : List (UInt8 × UInt8) := [(1, 0), (0, 0), (0, 4)]

/-- What the box in front of his routine says itself. -/
def autoCells (e b : UInt8) : Cells := [(0x0E, .set [e]), (0x6FC, .set [b])]

/-- `$723`: the scroll is locked. -/
def locks : List UInt8 := (List.range 0x7E).map fun i => (i + 1).toUInt8

/-- At `$C00 + x`, facing `f`, at rest on the pole; `ys` is for `$CE`. -/
def gripCells (sc : Cells) (z : UInt8 × UInt8) (x f : UInt8) (ys : List UInt8) : Cells :=
  [(0x1D, .set [3]), (0x33, .set [f]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [x]), (0xCE, .set ys), (0xB5, .set [1]),
    (0x490, .set [0xFD, 0xFF]), (0x70B, .set [0]), (0x723, .set locks), (0x74E, .set [1]), (0x754, .set [z.1]), (0x714, .set [z.2])] ++ sc ++ poleMap

/-- Behind his routine, with `$1D` = `st`. -/
def gripPost (z : UInt8 × UInt8) (st x f : UInt8) (ys : List UInt8) : Cells :=
  [(0x1D, .set [st]), (0x33, .set [f]), (0x57, .set [0]), (0x705, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [x]), (0xCE, .set ys), (0xB5, .set [1]),
    (0x490, .set [0xFF]), (0x754, .set [z.1]), (0x714, .set [z.2])]

/-! ## With `$0E = 5` -/

/-- His two places on the pole, with `$CE`: at `$A0` to `$A4` his feet are on the block below the pole. -/
def grips : List (UInt8 × UInt8 × UInt8) :=
  [(0x59, 1, 0x9E), (0x59, 1, 0x9F), (0x59, 1, 0xA0), (0x59, 1, 0xA1), (0x59, 1, 0xA2), (0x59, 1, 0xA3), (0x59, 1, 0xA4), (0x67, 2, 0x9E), (0x67, 2, 0x9F), (0x67, 2, 0xA0)]
def settled (y : UInt8) : UInt8 := if y < 0xA0 then y else 0xA0
/-- `$1D` behind the pole: on the block, or 1 or 2 pixels above it. -/
def released (y : UInt8) : UInt8 := if y < 0xA0 then 2 else 0

def waits24 : List UInt8 := (List.range 24).map fun i => (i + 1).toUInt8

/-- `$789` is not 0. -/
def hangCase (sc : Cells) (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : Cells × Cells :=
  (setAll (gripCells sc z p.1 p.2.1 [p.2.2] ++ autoCells 5 1 ++ [(0x789, .set waits24)]), gripPost z 3 p.1 p.2.1 [settled p.2.2])
/-- `$789` was 0: 14 pixels further, or off the pole. -/
def nextPostTail (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : Cells :=
  if p.1 = 0x59 then gripPost z 3 0x67 2 [settled p.2.2] else gripPost z (released p.2.2) 0x6B 2 [settled p.2.2]
def nextPost (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : Cells := (0x789, .set [0x18]) :: nextPostTail z p
/-- `$789` is 0. -/
def nextCase (sc : Cells) (z : UInt8 × UInt8) (p : UInt8 × UInt8 × UInt8) : Cells × Cells :=
  (setAll (gripCells sc z p.1 p.2.1 [p.2.2] ++ autoCells 5 1 ++ [(0x789, .set [0])]),
    nextPost z p)

def overCases (f : Cells → UInt8 × UInt8 → UInt8 × UInt8 × UInt8 → Cells × Cells) (sc : Cells) : List (Cells × Cells) :=
  sizes.flatMap fun z => grips.map (f sc z)

/-- What it may write: not `$45`, `$400`, `$700`, `$703`, `$723`, `$746`, `$783` nor the screen's edges. -/
def holdRanges : List (UInt16 × UInt16) := [(3, 3), (0xEB, 0xEB), (0x1ED, 0x1F5), (0x484, 0x484), (0x490, 0x490)] ++
  poleRanges.filter (·.1 != 0x1EF)
def hangRanges : List (UInt16 × UInt16) := holdRanges.filter (·.1 != 0x789)

def hangOk (sc : Cells) : Bool := last.casesOk holdHints 0xB0E9 0xB15D 0xF5 hangRanges (overCases hangCase sc)
def nextOk (sc : Cells) : Bool := last.casesOk holdHints 0xB0E9 0xB15D 0xF5 holdRanges (overCases nextCase sc)

end Smb.Level.Surface.Home
