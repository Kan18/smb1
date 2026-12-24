import Smb.Level.Play.HurtCuts
import Smb.Level.Play.Drift

/-!
# An even frame in which he does not blink, turn by turn: the boxes and the checks

From the enemies: the fireballs (`fire`), six turns from `$AF05` to `$AF08` with the ways between them (`next`), and the rest of the frame. In front of a turn he is untouched (`freeB`), has stomped (`bounceB`:
`$791` is not 0 any more, so nobody hurts him), or is interrupted (`goneB`). Each class and slot has a check of its own. Nothing is asked of what is in the slots.
`fire` is with the hints of the plain tail: with `tailH` it takes more than ten minutes.
-/
namespace Smb.Level.Play.Hurt
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- In or behind slot `k`'s turn. -/
def slotCells (k : Foe) (lo mid hi : Cells) : Cells :=
  (8, .set [k.x]) :: (lo ++ ((0x1FA, .set [0x77]) :: (0x1FB, .set [0x81]) :: (0x1FC, .set [0x10, 0x11, 0x14, 0x15]) :: (0x340, .set [0]) :: (mid ++ (0x773, .set [0, 6]) :: hi)))
def slotAt (pc : UInt16) (k : Foe) (lo mid hi : Cells) : Box := { extEntry pc 0xF9 with x := .set [k.x], cells := slotCells k lo mid hi }

/-- `$791` in front of slot `k`, if he has stomped: at most one stomp a turn. -/
def stomps (k : Nat) : VS := .set ((List.range (k + 1)).map fun i => (i + 1).toUInt8)
def calmMid : Cells := [(0x70B, .set [0]), (0x747, .set [0])]
def freeB (k : Foe) : Box := slotAt 0xAF05 k [(9, evens), (0x0E, .set [8])] calmMid [(0x791, .set [0]), (0x79E, .set [0])]
def bounceB (k : Foe) : Box := slotAt 0xAF05 k [(9, evens), (0x0E, .set [8])] calmMid [(0x791, stomps k.val), (0x79E, .set [0])]
def goneMid : Cells := [(0x70B, .set [0]), (0x747, .set [0xFF])]
def goneB (pc : UInt16) (k : Foe) : Box := slotAt pc k [(0x0E, .set [9, 0xA, 0xB, 0xC])] goneMid []
def endB (pc : UInt16) (k : Foe) : Box := slotAt pc k [] [] []
/-- Behind the last turn, in control. -/
def overB : Box := slotAt 0xAF08 5 [(9, evens), (0x0E, .set [8])] calmMid []

/-- Untouched, `$79E` too. -/
def freeL : Follow := { held := 0x79E :: freeM.held }
def bounceL (k : Foe) : Follow := { held := [9, 0x0E, 0x70B, 0x747, 0x79E], loose := [(0x791, stomps (k.val + 1))] }
/-- Interrupted, up to the loader: the end of the game timer sets `$756` to 0 before it kills him. -/
def lostL : Follow := { held := hurtM.held, loose := [(0x756, .set [0])] }
def powerL : Follow := { held := [0x0E, 0x70B, 0x747] }

section
variable {A : Area} (k : Area.Hurts A)
/-- A turn: untouched so far, and after a stomp. -/
def Area.Hurts.turnJs (j : Foe) : List (Station A) := [(.opt, k.stompJ j, bounceL j), (.opt, k.injureJ, restM), (.opt, k.powerJ, powerL)]
def Area.Hurts.againJs : List (Station A) := [(.opt, k.powerJ, powerL)]
def Area.Hurts.lastJs : List (Station A) := [(.opt, k.forceJ, killM), (.must, k.loadJ, powerM)]
def Area.Hurts.goneJs : List (Station A) := [(.opt, k.forceJ, killM), (.must, k.loadJ, restM)]
end

end Smb.Level.Play.Hurt
