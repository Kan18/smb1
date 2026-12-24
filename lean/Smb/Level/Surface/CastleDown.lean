import Smb.Level.Surface.CastleHold

/-!
# Sliding down the pole (`$0E = 4`): the cases of the tables

His routine from `$B0E9` to `$B15D`, here with the stack pointer at `$F7` (`FlagpoleSlide` jumps to `AutoControlPlayer`): Down is held for him above `$9E`, and
he goes down by 1 or 2 pixels; from `$9E` on nothing is held and he stays. `$789` is 0 behind it, and the collision counts `$723` up in every frame.
`FlagpoleRoutine` (`$AF32` to `$AF35`) moves the flag `$D4` down by 1 or 2, and sets `$0E` to 5 when it is at `$AA`.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def spread (a b : Nat) : List UInt8 := (List.range (b - a)).map fun i => (a + i).toUInt8

/-- The button held for him, and `$CE` before and after: Down above `$9E`; none at `$9E` and `$9F`; none with his feet on the block. He can take hold from `$08` on: above it the collision does not look at his side. -/
def stages : List (UInt8 × List UInt8 × List UInt8) :=
  [(4, spread 0x08 0x9E, spread 0x08 0xA0), (0, [0x9E, 0x9F], [0x9E, 0x9F]), (0, [0xA0, 0xA1], [0xA0])]

/-- `$723` one by one. -/
def slideCase (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) (z : UInt8 × UInt8) (v : UInt8) : Cells × Cells :=
  (setAll (gripCells sc z 0x59 1 g.2.1 ++ autoCells 4 g.1 ++ rowsFrom 0 ++ [(0x723, .set [v])]),
    (0x0E, .set [4]) :: (0x723, .set [v + 1]) :: (0x789, .set [0]) :: gripPost z 3 0x59 1 g.2.2)

/-- As many as the flag needs from `$30` to `$AA`. -/
def counts : List UInt8 := spread 1 0x7C
def slideCases (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) : List (Cells × Cells) := sizes.flatMap fun z => counts.map (slideCase g sc z)

def slideRanges : List (UInt16 × UInt16) := [(3, 3), (0x0E, 0x0E), (0xEB, 0xEB), (0x1ED, 0x1EE), (0x484, 0x484), (0x490, 0x490), (0x723, 0x723)] ++ poleRanges

def slideOk (g : UInt8 × List UInt8 × List UInt8) (sc : Cells) : Bool := last.casesOk holdHints 0xB0E9 0xB15D 0xF7 slideRanges (slideCases g sc)

/-- The flag: `$D4` is `v`. -/
def flagCase (v : UInt8) : Cells × Cells :=
  ([(0x0E, .set [4]), (0x1B, .set [0x30]), (0x1D, .set [3]), (0xCE, .set (spread 0x08 0xA2)), (0xD4, .set [v])],
    if v < 0xAA then [(0x0E, .set [4]), (0xD4, .set [v + 1, v + 2])] else [(0x0E, .set [5]), (0xD4, .set [v])])
def flagCases : List (Cells × Cells) := (spread 0x30 0xAC).map flagCase
/-- What `FlagpoleRoutine` writes, the digits of the score and the upload buffer in the last frame among it. -/
def flagRanges : List (UInt16 × UInt16) := [(0, 8), (0x0E, 0x0E), (0xD4, 0xD4), (0x10D, 0x10E), (0x133, 0x139), (0x1EC, 0x1F9), (0x200, 0x2FF),
  (0x300, 0x33F), (0x341, 0x362), (0x3AE, 0x3AE), (0x3B9, 0x3B9), (0x3D1, 0x3D1), (0x41C, 0x41C), (0x7D7, 0x7E8)]
def flagHints : String := frameHints ++ "track 1b\ntrack 1d\ntrack e\ntrack ce\ntrack d4\n"

end Smb.Level.Surface.Home
