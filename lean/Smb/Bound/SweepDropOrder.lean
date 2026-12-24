import Smb.Bound.SweepEndedOrder
import Smb.Level.Room.SideArea

/-!
# A death in the bonus room: the executable checks

As `SweepFellOrder` and `SweepEndedOrder`, for a death under the condition `keptRoom` with 0 in `$752` and `$75B`. The screen stays at page 0 there, so the next
start is at page 0 and the other player's halfway page is as before. If the game ends, the room's area type and the pointers to its data
are left behind; the screens of the game over do not look at them.
-/
namespace Smb.Bound.Sweep.Drop
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Room

/-- The room in play: the way out (`$752`) is not yet set, and the halfway page (`$75B`) is 0. -/
def held : Area := { keptRoom with G := paint keptRoom.G [(0x752, .set [0]), (0x75B, .set [0])] }
def downed : Area := muted held [6]

/-- The mask at `$80E7`, for `$762` and the number of players less one. -/
def downNode (v p : UInt8) : Node := heard downed.G (paint downed.G (downCase v (.set [0]) p ++ Smb.Bound.Sweep.downCells))

/-- The last life is lost in the room, as `doneG`. -/
def doneG (v p : UInt8) : Global := paint (downNode v p).g (scratch ++ [(0x770, .set [3]), (0x772, .set [0]), (0xFC, .set [0x80]),
  (0x776, .set [0, 0x80]), (0x71A, .top), (0x75A, .set (allBytes.filter fun b => 128 ≤ b)), (0x75B, .set [0]), (0x762, .set [v]), (0x77A, .set [p]), (0x759, .set [0])])

def downEnd (v p : UInt8) (m : Mark) : Bool :=
  let e := entry m.node.g
  (halves v true p).any (fun x => e.sub (entry (lostG x.1 x.2))) || e.sub (entry (doneG v p)) || awaits m

def downOk (v p : UInt8) : Bool := (parts (downNode v p)).all (sweeps (downEnd v p) dying 60000)

/-! ## After the last life -/

/-- What the room leaves behind: the pointers to its data, and its area type. -/
def left : Cells := forget [0xE7, 0xE8, 0xE9, 0xEA, 0x74E]

def screens (v : UInt8) : List Node := (Ended.screens v).map fun n => ⟨n.reg, paint n.g left⟩
def zeros (v : UInt8) : List Node := (Ended.zeros v).map fun n => ⟨n.reg, paint n.g left⟩
def turns (v : UInt8) : List Node := (Ended.turns v).map fun n => ⟨n.reg, paint n.g left⟩
def overs (v : UInt8) : List Node := screens v ++ zeros v ++ turns v

/-- The first run after the last life, behind the upload. -/
def firstNode (v p : UInt8) : Node :=
  between 0x80C6 regP (paint (doneG v p) ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

end Smb.Bound.Sweep.Drop
