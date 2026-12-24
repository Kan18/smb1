import Smb.Level.Surface.Last
import Smb.Level.Room.CalmDown

/-!
# On the pole with `$0E = 5`: his routine, cell by cell

The tables for `Castle`'s cases `hangs`, `over` and `off`: from `$B0E9` to `$B15A` with `$1D = 3`, at rest, at pixel `$C59` facing right or at
`$C67` facing left, for every `$789` up to `$18`. With `$789` not 0 nothing changes; at 0 he is moved by 14 or by 4 pixels, faces left, and
`$789` is `$18` again. What the box has to say besides: `$490` has bit 0 (`$FD` or `$FF`), Right is held, his size does not change, the scroll is locked,
and the screen's left edge is 16 to 128 pixels to his left (`screens`), or he would be held at its edge.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- What the stretch may write: not `$45`, `$400`, `$700`, `$703`, `$723`, `$783`, `$490` nor the screen's edges. -/
def poleRanges : List (UInt16 × UInt16) := [(0, 2), (4, 7), (0xA, 0xC), (0x1D, 0x1D), (0x33, 0x33), (0x57, 0x57), (0x6D, 0x6D), (0x86, 0x86),
  (0x9F, 0x9F), (0xB5, 0xB5), (0xCE, 0xCE), (0x1EF, 0x1F7), (0x3A1, 0x3A1), (0x3AD, 0x3AD), (0x3B8, 0x3B8), (0x3D0, 0x3D0), (0x416, 0x416),
  (0x433, 0x433), (0x499, 0x499), (0x4AC, 0x4AF), (0x6FF, 0x6FF), (0x705, 0x705), (0x70C, 0x70C), (0x714, 0x714), (0x775, 0x775), (0x789, 0x789)]

def rising (a n : Nat) : VS := .set ((List.range n).map fun i => (a + i).toUInt8)

/-- The screen from `$BD9` to `$C49`, with its right edge 255 pixels further. -/
def screens : List Cells := [
  [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, rising 0xD9 39), (0x71D, rising 0xD8 39)],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0C]), (0x71C, .set [0]), (0x71D, .set [0xFF])],
  [(0x71A, .set [0x0C]), (0x71B, .set [0x0D]), (0x71C, rising 1 73), (0x71D, rising 0 73)]]

/-- At `$C00 + x`, facing `f`, with `$789 = t`. -/
def poleCell (x f t : UInt8) : Cells := [(0x33, .set [f]), (0x57, .set [0]), (0x6D, .set [0x0C]), (0x86, .set [x]), (0x705, .set [0]), (0x789, .set [t])]
def poleMore : Cells := [(0x0E, .set [5]), (0x1D, .set [3]), (0x490, .set [0xFD, 0xFF]), (0x6FC, .set [1]), (0x70B, .set [0]), (0x723, .set [1]), (0x74E, .set [1])]
def polePre (sc : Cells) (x f t : UInt8) : Cells := (poleCell x f t ++ poleMore ++ sc).foldl (fun l d => Cells.set l d.1 d.2) []
def polePost (x f t : UInt8) : Cells := (0x1D, .set [3]) :: poleCell x f t

/-- The two places on the pole. -/
def spots : List (UInt8 × UInt8) := [(0x59, 1), (0x67, 2)]
/-- Where `$789 = 0` takes him from them. -/
def onward (x : UInt8) : UInt8 := if x = 0x59 then 0x67 else 0x6B
def ticks : List UInt8 := (List.range 25).map Nat.toUInt8

def poleCase (sc : Cells) (p : UInt8 × UInt8) (t : UInt8) : Cells × Cells :=
  (polePre sc p.1 p.2 t, if t = 0 then polePost (onward p.1) 2 0x18 else polePost p.1 p.2 t)
def poleCases (sc : Cells) : List (Cells × Cells) := spots.flatMap fun p => ticks.map (poleCase sc p)

def poleHints : String := frameHints ++
  "track 1d\ntrack 33\ntrack 57\ntrack 6d\ntrack 86\ntrack 789\ntrack 490\ntrack 705\ntrack c\ntrack 71a\ntrack 71b\ntrack 71c\ntrack 71d\n" ++
  "track 0\ntrack 7\ntrack 723\ntrack 6fc\ntrack b\ntrack a\ntrack 74e\ntrack 70b\nsplity f1f6 f22a\n"

end Smb.Level.Surface.Home
