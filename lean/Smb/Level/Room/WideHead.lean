import Smb.Level.Room.WideTail

/-!
# The first half of a frame in `roomWide`: the pause test, the timers, his routine and the collision

`wide_head_ok`: whatever his size, place and speed, the way from the pause test to the enemies ends in one of the boxes `lastWide`. The cut at
`$DDFA`, in front of the store of 2 to `$0E`, keeps the entry into the side pipe apart.

`wideAlts` lists his places behind the movement: at pixel -1 or 0 to 240, with `$B5` 1, or above the picture, or below it. Where his head
is in the pipe's column (pixel 200 to 215) also the size, the height and the tile of the mouth are told apart: a head at `$1F` bumps nothing.
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def leftOf : Cells := [(0x6D, .set [0xFF]), (0x86, .set [0xFF])]
def xSpan (a n : Nat) : Cells := [(0x6D, .set [0]), (0x86, spanSet a n)]
/-- `$B5` 1, with his state; 0 or from `$82`, above the picture; 2 to `$81`, below it. -/
def onScreen : Cells := [(0xB5, .set [1]), (0x1D, .set [0, 1, 2])]
def aboveIt : Cells := [(0xB5, .set (0 :: (List.range 0x7E).map fun i => (0x82 + i).toUInt8))]
def belowIt : Cells := [(0xB5, spanSet 2 0x80)]

def headSizes : List (Cells × Nat) := [([(0x754, .set [0]), (0x714, .set [0])], 0xBC), ([(0x754, .set [1])], 0xAE), ([(0x754, .set [0]), (0x714, .set [4])], 0xAE)]
/-- His head in the pipe's column: at the mouth's row, with the tile `$1F` there or another one, or at another row. -/
def headAlts : List Cells := headSizes.flatMap fun (s, y) =>
  [[(0xCE, spanSet y 16), (mouthAt, .set [0x1F])], [(0xCE, spanSet y 16), (mouthAt, noMouth (gAt tidy.G mouthAt))],
    [(0xCE, .set (allBytes.filter fun u => u.toNat < y || y + 16 ≤ u.toNat))]].map fun l => xSpan 200 16 ++ onScreen ++ s ++ l
def wideAlts : List Cells :=
  [leftOf, xSpan 0 195, xSpan 195 5, xSpan 216 16, xSpan 232 9].map (· ++ onScreen) ++ headAlts ++ [leftOf, xSpan 0 241].flatMap fun x => [x ++ aboveIt, x ++ belowIt]

/-- What the collision reads, as in `frameHints`, and the count that the pipe sets. -/
def collisionReads : String := "reads dc64 0-8 b e 15-41 45 57 6c-a6 b5 cd-ee 132-14b 1a9 2a9 2fa-312 398 3a9 3c4 3e9-401 490 6bc 6d6 704 70e 714 716 71a-71c 723 748 74e 753-754 756-757 75a 75d-75e 770 784 79d 7d6-7ee 340 57 5ad 6de\n"

/-- The mouth's tile `$5AD` also for the readers of the block buffer and for the bump of a block, besides what `frameHints` lets them see. -/
def mouthReads : String :=
  "reads e3e8 3-7 6c-9d cd-e5 1a9 340 5ad\nreads e3e9 3-7 6c-9d cd-e5 1a9 340 5ad\nreads e3ec 3-7 6c-9d cd-e5 340 5ad\nreads e3f0 3-7 6c-9d cd-e5 340 5ad\n" ++
  "reads bced 0-8 25-41 6d 75-a6 b5 ce d6-ee 132-14b 2a9 2fa-312 398 3a9 3e9-401 6bc 714 748 74e 753-754 756 75a 75e 770 79d 7d6-7ee 340 5ad\n"

/-- The collision is followed for each of his states `$1D`, so that the pipe is entered in state 0, and the address of a tile is worked out
for each column by itself. -/
def wideHeadHints : String := walkHints ++ tidyExtra ++ "track 776\nsplitcr 776 80f0 8178\nforkrel bb51 8\nforkabs dc64 1d\nsplitc 1d\ntrack 6de\npsplita 9be1\n" ++ collisionReads ++ mouthReads

/-- Up to the timers' loop, behind it, and behind his routine. -/
def wideWait : Follow := { held := waiting.held ++ clockCells }
def wideDown : Follow := { held := wideWait.held.filter (· != 9) }
def wideMove : Follow := { held := ((moving []).held.filter fun a => a != 9 && a != 0x6DE) ++ clockCells, loose := airs ++ [(0x0E, .set [2, 6])] }

/-- Normal control, no change of size, 100 or more on the game timer, and the count for the way out not set. -/
def wideState : Cells := [(0x0E, .set [8]), (0x747, .set [0]), (0x70B, .set [0]), (0x7F8, nine), (0x6DE, .set [0])]

def wideHead : List (Station roomWide) :=
  [(.must, pauseJoint roomWide wide_limits, wideWait), (.gate, timersJoint roomWide wide_timers, wideDown),
    (.each, altJoint (moveJoint roomWide wide_limits wide_move) wideAlts, wideMove), (.opt, markJointAt roomWide wide_limits 0xDDFA, wideMove),
    (.opt, pushJoint roomWide wide_limits wide_push, wideMove)]

theorem wide_start : roomWide.startOk wideWait.held = true := by native_decide
set_option maxRecDepth 100000 in
theorem wide_gate : roomWide.gateOk frameHints wideWait.held = true := by native_decide
set_option maxRecDepth 100000 in
theorem wide_head_ok : roomWide.tripOk wideHeadHints (some (0xAEF6, lastWide)) none wideWait (cuts2 wideHead) [gateBox wideState] [] = true := by
  native_decide

end Smb.Level.Room
