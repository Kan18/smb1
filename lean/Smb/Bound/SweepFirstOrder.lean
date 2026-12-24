import Smb.Bound.SweepReloadMasks
import Smb.Bound.SweepOverOrder

/-!
# The load of a new game: the executable checks

The masks are those of the load after a lost life (`Reload.masks`), with what only a new game knows (`firstTurn`): the lives,
and that no coin and no score is left over. Each mask is checked against the others once more. At the end of the load more is
asked than there: `handed` also without `purse`, and `freshLayout`.
-/
namespace Smb.Bound.Sweep
open Smb.Abs

/-- What a new game sets, or what `InitializeGame` leaves, and the load does not touch: two lives to come for either player, no
coins, no halfway page, the hidden 1-up is on. -/
def firstTurn : Layout := [(0x753,0), (0x75A,2), (0x75D,1), (0x75E,0), (0x761,2), (0x764,1), (0x765,0)]

/-- At every control at the start of the level. The game timer shows 400: it has been set to 401, and the first tick is behind it, so that the next
one is `$18` = 24 frames of `$787` away, and it has not run out (`$759`). Nothing waits to be added to the digits, no score text and no enemy is there. The
first entry of the enemy data is behind it too: it is the pointer to the bonus room, which goes to `$750`. -/
def startLayout : Layout := [(0x7F8,4), (0x7F9,0), (0x7FA,0), (0x787,0x18), (0x759,0),
  (0x134,0), (0x135,0), (0x136,0), (0x137,0), (0x138,0), (0x30,0), (0x31,0), (0x32,0),
  (0x739,3), (0x73A,1), (0x73B,0), (0x0F,0), (0x10,0), (0x11,0), (0x12,0), (0x13,0), (0x14,0),
  (0x750,0xC2), (0x751,0), (0x760,0), (0x71B,0), (0x71D,0xFF)]

/-- At the first control of a new game. -/
def freshLayout : Layout := startLayout ++ firstTurn

/-- After a handler run control is there, in the state above, or the load goes on. -/
def settles (rows : List Node) (m : Mark) : Bool :=
  let n := entry m.node.g
  (handed n && handed (purse n) && exactly n freshLayout) || (parts n).all fun x => rows.any (inside x)

/-- One handler run of the load, as `rowOk`, with any end `post`. -/
def loadOk (post : Mark → Bool) (r : Node) : Bool :=
  if eqByte r.g 0x772 3 then
    entryOk r && quiet r.g && passes (upto steady 0x80E4) 3000 (between 0x808F plainP r.g) fun m =>
      quiet m.node.g && soundDoor bornDoor m.node && sweeps post playing 60000 (heard bornDoor.g m.node.g)
  else sweeps post steady 60000 r

namespace First

def rows : List Node := Reload.masks.map fun r => ⟨r.reg, paint r.g (firstTurn.map fun c => (c.1, .set [c.2]))⟩

end First
end Smb.Bound.Sweep
