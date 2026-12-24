import Smb.Level.Surface.StoneCalls

/-!
# Row 7 of the columns 200 to 203 stays empty once it is drawn: the cuts

The cells `swept` are those of the blocks in the columns 168 to 171. While a struck tile waits to be put back (`NoTile` does not hold) it may still come into them. So here none waits, and he is too far right to strike one
(`places`). Then nothing but the loader and a 0 comes there: the cells are followed from the start of a frame to the enemies, in `soonV` and `lastV`, and from there up to the loader's turn in `void`. The rest is as in `StoneKit`.
-/
namespace Smb.Level.Surface.Sweep
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Void
open Home (loaderCells)

/-! ## Data of 1-1 -/

/-- Row 7 of the columns 200 to 203. -/
def swept : List UInt16 := [0x578, 0x579, 0x57A, 0x57B]
/-- From pixel 2844 on: no probe of his reads a column with a block. -/
def places : List (UInt8 × UInt8 × UInt8) := [(0xB, 0x1C, 0xDF), (0xB, 0xE0, 0xFF), (0xC, 0, 0x66)]

/-! ## What is held -/

def more : List UInt16 := loaderCells
/-- No block bounces, but pieces may fly; no tile waits. -/
def quiet : Cells := [(0x26, .set [0, 2, 0x12]), (0x27, .set [0, 2, 0x12]), (0x3EC, .set [0]), (0x3ED, .set [0])]
/-- And the four cells: an enemy under the blank of a bounce (`$23`) writes a 0 there, so what is empty stays empty. -/
def soft : Cells := quiet ++ swept.map fun a => (a, .set [0])
def with_ (m : Follow) : Follow := { held := more ++ m.held, loose := soft ++ m.loose }
def firsts : List UInt16 := Void.firsts ++ (more ++ soft.map (·.1))
/-- `soonK`, where he is right of the blocks. -/
def soonP : Ways soonV := { soonK with bands := bandsOf places }
/-- At the enemies. -/
def mids : List Box := lastRoam.map fun b => { b with cells := sorted (b.cells ++ quiet) }

def startOk (A : Area) : Bool := A.startOk firsts
def half (A : Area) (h : String) (js : List (Station A)) (m : Follow) (st : Cells) : Bool :=
  A.tripOk h (some (0xAEF6, mids)) none (with_ m) (cuts2 (js.map fun j => (j.1, j.2.1, with_ j.2.2))) [gateBox (st ++ quiet)] []
def tailOk (h : String) : Bool := void.tripOk h none none (with_ Void.way) [(.must, Stone.turnCut, with_ Void.way)] mids []

/-- The slots' states are followed, and the four columns apart from each other. -/
def quietHints : String := "\ntrack 26 27\ntrack 3ec 3ed\n"
def wayH : String := wayHints ++ quietHints
def hurtH : String := hurtHints ++ quietHints
def tailH : String := tailHints ++ slide ++ Map.markHints ++ "\n" ++
  String.join (["e40b e431", "dcc4 dcf6", "df8f dfb8", "bced bd4b", "e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7", "e40b e41e"].map fun s => "splitcb 6 " ++ s ++ " 1 6 7 8 9 a b c d e d0\n") ++
  String.join (["e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7"].map fun s => "splitcb 2 " ++ s ++ " 70\n") ++
  -- the store itself (`$E007`): kept apart up to the next instruction
  "splitcb 6 dff5 e009 8 9 a b c\nsplitcb 2 dff5 e009 70 80\n" ++
  slotHints ++ quietHints ++ "track 578 57b\n"

end Smb.Level.Surface.Sweep
