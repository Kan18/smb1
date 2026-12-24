import Smb.Level.Play.FoeRow
import Smb.Level.Surface.LateOwnDead0

/-!
# The goombas of 1-1 in their row: what is run

The floor is row 11 of the block buffer, tile `$54`, and the goombas' height on it is `$B8`. `RowFoe0` and `RowFoe1` run the checks of `Play.RowChecks` for the slots 0 and 1; `RowTurn` has the turns.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- **1-1's numbers.** -/
def rowHeight : UInt8 := 0xB8
def rowTiles : List UInt8 := [0x54]

/-- The height of the other goomba. -/
def rowMates (k : Foe) : List UInt16 := if k = 0 then [Foe.top 1, Foe.sheet 1] else [Foe.top 0, Foe.sheet 0]
/-- In the turn: the return addresses to `$AF08` and further up, and the frame's stage. -/
def rowTail (k : Foe) : Cells := [(0x1F8, .set [0x07]), (0x1F9, .set [0xAF])] ++ turnC k

/-! ## Hints -/

def rowHex (a : UInt16) : String := hex a.toNat
def rowTrack (k : Foe) : String := turnR (if k = 0 then [0] else [0, 1]) ++
  String.join ([k.top, k.sheet, k.page, k.pixel].map fun a => "\ntrack " ++ rowHex a) ++ "\nsplitcr " ++ rowHex k.state ++ " 8000 ffff\n"
/-- The tile's address is kept apart, from `$DFC1` to the block buffer's routine. -/
def rowTile (b : Berth) : String := "track " ++ rowHex (cellOf rowHeight b.column) ++ "\n" ++ String.join (["2", "3", "4", "5", "6", "7"].map fun a => "track " ++ a ++ "\n") ++
  String.join (["9be1", "e3f0", "e388", "e1ae", "e1b5"].map fun f => "reads " ++ f ++ " 0-7ff\npsplita " ++ f ++ "\npsplity " ++ f ++ "\n") ++
  "reads dfc1 0-7ff\nreads da33 0-7ff\nsplitcr 6 e3f0 e41e\nsplitcr 2 e3f0 e41e\n"

/-! ## The checks -/

def rowDraw (k : Foe) : Bool := late.stepsOk (rowTrack k ++ bitsR) k (rowTail k) 0xC8E0 0xC8F1 (rowMates k ++ standing k rowHeight) (rowOn k rowHeight) [rowOn k rowHeight]
def rowFloor (k : Foe) (b : Berth) (t : UInt8) : Bool := late.stepsOk (rowTrack k ++ rowTile b) k (rowTail k) 0xC8F1 0xC8F7 (rowMates k)
  (rowOn k rowHeight ++ (b.cells k ++ [(cellOf rowHeight b.column, .set [t])])) [rowOn k rowHeight, deadFoe k]
def rowStay (k : Foe) : List Cells := [rowOn k rowHeight, deadFoe k]
def rowTouch (k : Foe) : Bool := (rowStay k).all fun q => late.stepsOk (rowTrack k) k (rowTail k) 0xC8F7 0xC8FA (rowMates k) q (rowStay k)
def rowMove (k : Foe) : Bool := (rowStay k).all fun q => late.stepsOk (rowTrack k) k (rowTail k) 0xC8FA 0xD6D5 (rowMates k) q [rowOn k rowHeight, deadFoe k, offFoe k]
def rowRest (k : Foe) : Bool := rowDraw k && rowTouch k && rowMove k
def rowFloors (k : Foe) : Bool := berths.all fun b => rowTiles.all (rowFloor k b)

/-- The turns of a slot in which nobody has a row: empty, the star flag, a defeated goomba. The other one's height stays. -/
def rowIdle (k : Foe) (q : Cells) : Bool :=
  late.familiesOk (turnR [0, 1]) (.set [k.x]) 0xAF05 0xAF08 0xF9 (famOf (rowMates k) [tailCase (turnC k) q [offC k, q]])
end Smb.Level.Surface
