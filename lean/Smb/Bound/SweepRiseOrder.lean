import Smb.Bound.SweepRoomOrder
import Smb.Level.Surface.WalkData

/-!
# Out of the bonus room and up the exit pipe of 1-1: the executable checks

As `SweepRoomOrder`, for the load that follows the side pipe: 1-1's main area from page 10. The condition of play is that of
`walk`, the surface before the flagpole is loaded, and at the end he is in control on top of the pipe.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-- The halfway pages of the two players. A player may have started at the halfway page, 5, after a death. -/
def halfway : Cells := [(0x75B, .set [0,5]), (0x762, .set [0,5])]

/-- The surface's condition, with these. -/
def surfaceDoor : AreaDoor := let d := door Smb.Level.Surface.walkText; { d with g := paint d.g halfway }

/-- The same before control: `$0E` is 0 or 7, the way in is a pipe (`$752 = 2`), and the area pointer is the old one until the
enemy data has been read. -/
def bornCells : Cells := [(0x0E, .set [0,7]), (0x765, .top), (0x750, .set [0xA5,0xC2]), (0x751, .set [0,0x0A]), (0x752, .set [0,2])]
def riseDoor : AreaDoor := { surfaceDoor with g := paint surfaceDoor.g bornCells }

/-- Cells that play on the surface wants with one value or two, that the load does not write, and that `openRoom` leaves free.
Of the halfway pages the load reads the player's own: if it is not 0, it writes 2 to `$710`, which the way in by a pipe does not
use. The entrance clears it. -/
def carried : Cells := [(0x75D, .set [0,1]), (0x764, .set [0,1]), (0x7FF, .set [0xA5])] ++ halfway ++
  ([0x74C,0x74D,0x767,0x768,0x769] ++ span 0x76B 5 ++ [0x771] ++ span 0x77B 4 ++ span 0x7A2 5 ++
    [0x7AE,0x7AF,0x7BC,0x7C2,0x7C3,0x7C8,0x7C9] ++ span 0x7CB 12 ++ span 0x7FB 4).map fun a => (a, .set [0])

/-- What differs from the end of the descent (`leaveCells`): the destination is `$A5`, page 10, by a pipe that he comes out of,
and 200 units or more of game time are left. -/
def exitCells : Cells := [(0x750, .set [0xA5]), (0x751, .set [0x0A]), (0x752, .set [2]), (0x7F8, .set [2,3,4,5,6,7,8,9]),
  (0x7F9, below 10)]

/-- What is asked of the state behind the last handler run in the room. -/
def exitG : Global := paint (Array.replicate 0x800 .top)
  (exitCells ++ (leaveCells.filter fun c => !(exitCells ++ carried).any (·.1 == c.1)) ++ anyTune ++ scoreDigits ++ carried)

/-- What control on the surface is besides the surface's condition. -/
def risenLayout : Layout := [(0x770,1), (0x772,3), (0x0E,8), (0x75F,0), (0x75C,0)]

def risenReady (n : Node) : Bool := exactly n risenLayout && surfaceDoor.check n

/-- The first run of the load, behind the upload. -/
def exiting : Node := between 0x80C6 regP (paint exitG ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

/-- As `roomOrd`, but the second digit of the game timer stays a digit. -/
def exitOrd : Order := { roomOrd with
  relax := fun s => if s.reg.pc == 0x80F0 then let n := roomOrd.relax s; ⟨n.reg, paint n.g [(0x7F9, gAt s.g 0x7F9)]⟩ else roomOrd.relax s }

/-- One handler run from a mask in which the engine runs, as `fallOk`. -/
def climbOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  entryOk r.2 && quiet r.2.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor riseDoor m.node && sweeps (paysRoom fin rows r.1) playing 60000 (heard riseDoor.g m.node.g)

def riseRowOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  if eqByte r.2.g 0x772 3 then climbOk fin rows r else sweeps (paysRoom fin rows r.1) steady 60000 r.2

def sizedRows (v w : UInt8) (base : List Ranked) : List Ranked := base.map fun r => (r.1, sized v w r.2)

/-- The first run, for one size and status. `d` is the least number of charges. -/
def exitOk (fin : Node) (base : List Ranked) (d : Nat) (v w : UInt8) : Bool :=
  sweeps (paysRoom (sized v w fin) (sizedRows v w base) d) (tuned (melody silent) exitOrd) 60000 (sized v w exiting)

/-- `n` masks from the `k`th on, against all masks. -/
def riseOk (fin : Node) (base : List Ranked) (k n : Nat) (v w : UInt8) : Bool :=
  let rows := sizedRows v w base
  ((rows.drop k).take n).all (riseRowOk (sized v w fin) rows)

end Smb.Bound.Sweep
