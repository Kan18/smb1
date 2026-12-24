import Smb.Bound.SweepRoomPhaseFirst
import Smb.Bound.SweepRiseKeep

/-!
# `$77F` in the load behind the side pipe: the executable checks

As `SweepRoomPhaseOrder`, but the masks of `Rise.base` need no ranks of their own: each fixes the frame counter `$09`, and rank and `$09` add up to
120 (`countedRow`). So a run from a mask only has to be followed to see that it moves `$77F`, or leaves `$09` as it is and `$77F` too, and that
it does not clear the area. That is asked of the masks before he rises; of the others `Area.clock_phase` says it.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Level

/-- Rank and frame counter, and `$747` is 0. -/
def countedRow (r : Ranked) : Bool := (match gAt r.2.g 0x09 with | .set [v] => r.1 + v.toNat == 120 | _ => false) && eqByte r.2.g 0x747 0

def earlyPhases (r : Ranked) : Bool :=
  let stay (e : Mark) := (gAt e.node.g 0x09).sub (gAt r.2.g 0x09)
  entryOk r.2 && quiet r.2.g &&
  if eqByte r.2.g 0x772 3 then passes (halting steady [0x80E4] leaves77F) 3000 (between 0x808F plainP r.2.g) fun m =>
    quiet m.node.g && soundDoor riseDoor m.node && phases playing leavesAll (fun _ => true) stay (heard riseDoor.g m.node.g)
  else phases steady leavesAll (fun _ => true) stay (between 0x808F plainP r.2.g)

/-- The first run, not frozen: it moves `$77F`. As `firstPhases`. -/
def exitPhases : Bool := passes (halting firstOrder [0x80F0] leavesTwo) 60000 exiting fun m =>
  quiet m.node.g && tocks forgetless firstOrder leaves77F (fun _ => true) (fun _ => false) (unfrozen m.node)

def unrisen : List Ranked := Rise.base.filter fun r => !goesUp r

end Smb.Bound.Sweep
