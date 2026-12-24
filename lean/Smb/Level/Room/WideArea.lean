import Smb.Level.Room.CalmArea
import Smb.Level.Room.SideStart
import Smb.Level.Play.Checks

/-!
# The bonus room, whoever plays and whatever he does

`roomWide` is `tidy` (the room with a game timer in digits) with what play in the room leaves as it is: the cells of `roomKept`, the time is not up
(`$759`), the count for the way out (`$6DE`) is 0 or as the pipe sets it, `$752`
and `$75B` are 0, tile `$1F`, the mouth of the
side pipe, only at `$5AD`, and in the slots for small objects at most coins (`coinTie`). Nothing is said
about Mario: size, status, player, place and height are free, and so are the coins and bricks of the room.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

/-- The mouth of the side pipe in the block buffer: page 0, row 10, column 13. -/
def mouthAt : UInt16 := 0x5AD
def noMouth : VS → VS
  | .top => .top
  | .set l => .set (l.filter (· != 0x1F))

/-- Tile `$1F` is there only, and in no tile that waits to be put back. -/
def mouthCells : Cells :=
  ((bufferCells.filter fun a => a != mouthAt) ++ [0x3E8, 0x3E9]).map fun a => (a, noMouth (gAt tidy.G a))

def wideCells : Cells := (0x759, .set [0]) :: (0x6DE, .set [0, 0xA0]) :: roomKept ++ mouthCells ++ ([0x30, 0x31, 0x32].map fun a => (a, slotSet)) ++
  [(0x752, .set [0]), (0x75B, .set [0])]

/-- `slotText` for relation 8. -/
def slotTextW : String :=
  let l := String.intercalate "," ((List.range 0x30).map fun n => String.ofList (Nat.toDigits 16 n))
  s!"rel {tidy.rels.size} 30={l} 31={l} 32={l}\n"

def roomWide : Area := { tidy with text := tidy.text ++ slotTextW, G := paint tidy.G wideCells, rels := tidy.rels.push coinTie }

theorem wide_limits : roomWide.limitsOk = true := by native_decide
theorem wide_spec : roomWide.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem wide_ext : roomWide.ext.size = 0 := by native_decide

theorem mouth_start : ((0x759, VS.set [0]) :: (0x6DE, .set [0]) :: (0x752, .set [0]) :: (0x75B, .set [0]) :: [(0x1FD, VS.set [0xA5]), (0x750, .set [0xA5]), (0x751, .set [0x0A])] ++ mouthCells).all
    (fun d => (gAt RoomLoad.arrival.g d.1).sub d.2) = true := by native_decide

end Smb.Level.Room
