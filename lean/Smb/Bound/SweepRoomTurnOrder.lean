import Smb.Bound.SweepRoomPhaseOrder

/-!
# Whose turn it is (`$753`) in the load of the bonus room: the executable checks

Every handler run from a mask of `SweepRoomMasks`, and the first run of the load, is swept once more with one test: no instruction writes `$753`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

def leavesTurn (n : Node) : Bool := writesIn (· != 0x753) n

def rowTurns (n : Node) : Bool := entryOk n && quiet n.g &&
  if eqByte n.g 0x772 3 then passes (halting steady [0x80E4] leavesTurn) 3000 (between 0x808F plainP n.g) fun m =>
    quiet m.node.g && soundDoor fallDoor m.node && quiet (heard fallDoor.g m.node.g).g &&
      passes (keeping playing leavesTurn) 60000 (heard fallDoor.g m.node.g) back
  else passes (keeping steady leavesTurn) 60000 (between 0x808F plainP n.g) back

/-- The masks from number `i * 23` on, 23 of them. -/
def turnsPart (rows : List Ranked) (i : Nat) : Bool := ((rows.drop (i * 23)).take 23).all fun r => rowTurns r.2

/-- The first run, behind the upload. -/
def firstTurns : Bool := passes (keeping firstOrder leavesTurn) 60000 leaving back

end Smb.Bound.Sweep
