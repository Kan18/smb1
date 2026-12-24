import Smb.Bound.SweepOverOrder
import Smb.Level.Play.RoomData

/-!
# The load of 1-1's bonus room: the executable checks

As for the load after a death (`SweepReloadOrder`): each mask of the load is a source and a target of the check. The differences:
the condition for play is the room's, and at the end he is in control in the room.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-- Cells of the room's condition that play in the room never needs: coins, lives, the hidden 1-up, the other player's cells
except his level, and cells without a use. The room's frame check passes with any values there. -/
def roomFree : List UInt16 :=
  [0x74C,0x74D,0x755,0x759,0x75A,0x75D,0x75E,0x761,0x762,0x764,0x765,0x767,0x768,0x769] ++ span 0x76B 5 ++ [0x771] ++ span 0x77B 4 ++
    span 0x7A2 13 ++ [0x7AF,0x7BC,0x7C2,0x7C3,0x7C8,0x7C9] ++ span 0x7CB 12 ++ span 0x7FB 5

/-- The room's condition with these cells free. -/
def openDoor : AreaDoor := let d := door Smb.Level.Play.roomText; { d with g := paint d.g (forget roomFree) }

/-- The same before control: `$0E` is 0 or 7. -/
def fallDoor : AreaDoor := { openDoor with g := paint openDoor.g [(0x0E, .set [0,7]), (0x765, .top)] }

/-- The sound cells at the end of the descent: any effect, any music that play can have, at any place. -/
def anyTune : Cells := (tune.filter fun c => c.1 != 0xFC && c.1 != 0x7B1) ++ [(0xFC, .set silent), (0x7B1, .set silent)]

/-- What is asked of the state behind the last handler run of the descent, besides the sound cells and the score. -/
def leaveCells : Cells := [
  -- the idle loop's return address and flags
  (0x1FD, .set [0xA5]), (0x1FE, .set [0x57]), (0x1FF, .set [0x80]),
  -- mode 1, task 0, 1-1, for both players
  (0x770, .set [1]), (0x772, .set [0]), (0x75F, .set [0]), (0x75C, .set [0]), (0x763, .set [0]), (0x766, .set [0]), (0x760, .set [0]),
  -- the screen
  (0x340, .set [0]), (0x773, .set [0]), (0x722, .set [0]), (0x778, .set [0x10,0x11,0x14,0x15]), (0x779, .set [0x06,0x1E]),
  (0x776, .set [0,0x80]), (0x6E0, below 3), (0x775, below 4),
  -- the destination: area $C2, page 0, by a pipe
  (0x750, .set [0xC2]), (0x751, .set [0]), (0x752, .set [1]), (0x75B, .set [0]), (0x758, .set [0]), (0x757, .set [0]), (0x76A, .set [0]),
  -- the player; the time is not up, and will not be in the first frame of control: 100 units or more are left
  (0x759, .set [0]), (0x7F8, .set [1,2,3,4,5,6,7,8,9]),
  (0x753, below 2), (0x754, below 2), (0x756, below 3), (0x77A, below 2)]

/-- The first run of the load. As `overOrd`, but the first digit of the game timer matters. -/
def roomOrd : Order := { overOrd with
  relax := fun s =>
    if s.reg.pc == 0x80F0 then
      ⟨{ s.reg with a := .top, x := .top, y := .top, p := regP },
        paint s.g (forget (span 0x780 0x22 ++ span 0x7D7 0x21 ++ [0x7F9,0x7FA,0x747,0x1FA,0x1FB]) ++ scoreDigits)⟩
    else overOrd.relax s }

def leaveG : Global := paint (Array.replicate 0x800 .top) (leaveCells ++ anyTune ++ scoreDigits)

/-- What the start of play in the room is besides the room's condition. -/
def roomLayout : Layout := [(0x770,1), (0x772,3), (0x0E,8), (0x75F,0), (0x75C,0)]

def roomReady (n : Node) : Bool := exactly n roomLayout && openDoor.check n

/-! ## Masks with ranks

`$754` and `$756`, his size and status, are read during the load but never written. So the check is done once for each pair of
values, and the values carry over. -/

def sized (v w : UInt8) (n : Node) : Node := ⟨n.reg, paint n.g [(0x754, .set [v]), (0x756, .set [w])]⟩

/-- The first run of the load, behind the upload. -/
def leaving : Node := between 0x80C6 regP (paint leaveG ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

/-- As `pays`: after a handler run from a mask of rank `d` he is in control, the state fits `fin`, and `d` is paid, or the rest of
`d` is left to pay. -/
def paysRoom (fin : Node) (rows : List Ranked) (d : Nat) (m : Mark) : Bool :=
  let n := entry m.node.g
  let cost := if m.seen then 2 else 1
  (decide (d ≤ cost) && inside n fin) || (parts n).all fun x => rows.any fun r => decide (d ≤ r.1 + cost) && inside x r.2

def fallOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  entryOk r.2 && quiet r.2.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor fallDoor m.node && sweeps (paysRoom fin rows r.1) playing 60000 (heard fallDoor.g m.node.g)

def roomRowOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  if eqByte r.2.g 0x772 3 then fallOk fin rows r else sweeps (paysRoom fin rows r.1) steady 60000 r.2

/-- The whole check for one size and status: the first run from `Leaving`, and every mask. `d` is the least number of charges. -/
def roomOk (fin : Node) (base : List Ranked) (d : Nat) (v w : UInt8) : Bool :=
  let rows := base.map fun r => (r.1, sized v w r.2)
  let fin := sized v w fin
  sweeps (paysRoom fin rows d) (tuned (melody silent) roomOrd) 60000 (sized v w leaving) && rows.all (roomRowOk fin rows)

end Smb.Bound.Sweep
