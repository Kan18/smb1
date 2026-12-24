import Smb.Bound.SweepRoomOrder
import Smb.Level.Surface.WalkData

/-!
# Loading 1-1 at the halfway page: the executable checks

As for the bonus room (`SweepRoomOrder`): each mask of the load is a source and a target of the check, with a rank. The
differences: the level starts at page 5 (`$75B`), the condition for play is `walk`'s, 1-1's surface before the flagpole, and the
level's game timer is set, so nothing is asked of its digits.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-- The other player's halfway page: that player may have reached it too. The load does not touch this cell. -/
def otherHalf : Cells := [(0x762, .set [0,5])]

/-- The condition of play at the end of the load, for either value of `$762`. -/
def walkDoor : AreaDoor := let d := door Smb.Level.Surface.walkText; { d with g := paint d.g otherHalf }

/-- What differs before control: `$0E` is 0 or 7, and in the first of these runs the game timer (`$757`), the halfway page
(`$75B`) and the area pointer (`$750`, `$751`) are as at the start of the load. -/
def hatchCells : Cells := [(0x0E, .set [0,7]), (0x750, .set [0x25,0xC2]), (0x751, .top), (0x757, .set [0,1]), (0x75B, .set [0,5])]

/-- The condition of play with these cells. -/
def hatchDoor : AreaDoor := { walkDoor with g := paint walkDoor.g hatchCells }

/-- The cells from `$74C` on which the load does not clear, except the timers (`$780` to `$7A1`): as play on the surface has them. -/
def lastingCells : Cells :=
  ((span 0x74C 0xB4).filter fun a => !(0x780 ≤ a && a ≤ 0x7A1)).map fun a => (a, gAt walkDoor.g a)

/-- What is asked of the state behind the handler run in which the life is lost, besides `lastingCells`, the sound cells and the score. -/
def halfCells : Cells := [
  -- the idle loop's return address and flags
  (0x1FD, .set [0xA5]), (0x1FE, .set [0x57]), (0x1FF, .set [0x80]),
  -- mode 1, task 0
  (0x770, .set [1]), (0x772, .set [0]), (0x0E, .set [0]),
  -- the screen
  (0x340, .set [0]), (0x773, .set [0]), (0x722, .set [0]), (0x778, .set [0x10,0x11,0x14,0x15]), (0x779, .set [0x06,0x1E]),
  (0x776, .set [0,0x80]), (0x6E0, below 3), (0x775, below 4),
  -- 1-1 from the halfway page, by no other entrance; the game timer is to be set, and the time is not up
  (0x750, .set [0x25]), (0x751, .top), (0x752, .set [0]), (0x75B, .set [5]), (0x758, .set [0]), (0x757, .set [1]), (0x759, .set [0]),
  -- the player: small, and a life is left
  (0x754, .set [1]), (0x756, .set [0]), (0x75A, below 128)]

/-- After the loss of a life at the halfway page or behind it. The sound engine is about to be silenced (`$FC`). -/
def halfG : Global := paint (Array.replicate 0x800 .top) (lastingCells ++ anyTune ++ scoreDigits ++ halfCells ++ [(0xFC, .set [0x80])])

/-- The first run of the load, behind the upload. -/
def halved : Node := between 0x80C6 regP (paint halfG ((0x778, .set [0x10, 0x11, 0x14, 0x15]) :: forget [0, 1, 0x1F8, 0x1F9, 0x1FA, 0x1FB, 0x1FC]))

/-- The order of that run. -/
def halfOrd : Order := tuned (melody silent) overOrd

/-- What the first normal control is besides the condition of play. -/
def walkReady (n : Node) : Bool := exactly n [(0x770,1), (0x772,3), (0x0E,8), (0x75F,0), (0x75C,0)] && walkDoor.check n

/-- As `paysRoom`: after a handler run from a mask of rank `d` he is in control, the state satisfies the condition of play and
fits `fin`, and `d` is paid, or the rest of `d` is left to pay. The two are asked separately, because the masks of control
differ in cells that a relation of the condition ties together. -/
def paysHalf (fin : Node) (rows : List Ranked) (d : Nat) (m : Mark) : Bool :=
  let n := entry m.node.g
  let cost := if m.seen then 2 else 1
  (decide (d ≤ cost) && walkReady n && inside n fin) || (parts n).all fun x => rows.any fun r => decide (d ≤ r.1 + cost) && inside x r.2

/-- A mask in which the game engine runs already. -/
def hatchOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  entryOk r.2 && quiet r.2.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor hatchDoor m.node && sweeps (paysHalf fin rows r.1) playing 60000 (heard hatchDoor.g m.node.g)

def halfRowOk (fin : Node) (rows : List Ranked) (r : Ranked) : Bool :=
  if eqByte r.2.g 0x772 3 then hatchOk fin rows r else sweeps (paysHalf fin rows r.1) steady 60000 r.2

end Smb.Bound.Sweep
