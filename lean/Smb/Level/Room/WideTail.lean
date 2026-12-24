import Smb.Level.Room.WideClock

/-!
# The second half of a frame in `roomWide`: the enemies, the blocks, the game timer

From `$AEF6` to `$8178`, with `$0E` 8, 2 (he has walked into the side pipe) or 6 (he has fallen out of the picture) and 100 or more on the game
timer: `wide_tail_ok`. None of his cells changes, and of the game timer at most a unit goes (`Spent`).
-/
namespace Smb.Level.Room
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def tidyExtra : String := "forkrel 84c3 7\nforkrel bbfe 7\nforkterm bbfe 5\nforkrel c047 7\nforkrel b855 7\npin 134 139\ntrack 134 139\n"
/-- The coins in the slots for small objects. -/
def coinExtra : String := "\nforkrel bb96 8\nforkterm bb9e 5\nforkx bb9e 2a\nforkterm bbe8 5\nforkterm bbf4 5\npsplit bb9e 8\npsplit bbe8 8\npsplit bbf4 8\n"
def wideTailHints : String := calmTailHints ++ tidyExtra ++ coinExtra

/-- What the second half leaves alone. -/
def behindCells : List UInt16 := his ++ [0x71A, 0x71C, 0x57, 0xCE, 0xB5, 0x9F, 0x433, 0x1D, 0x0E, 0x747, 0x70B, 0x6DE]
def tailed : Follow := { held := behindCells ++ clockCells }

def lastBase : Cells := [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x340, .set [0]), (0x70B, .set [0]), (0x747, .set [0]), (0x773, .set [0, 6]), (0x7F8, nine)]
def lastBox (l : Cells) : Box := { extEntry 0xAEF6 0xF9 with cells := sorted (l ++ lastBase) }
def spanSet (a n : Nat) : VS := .set ((List.range n).map fun i => (a + i).toUInt8)
/-- At the enemies: still in normal control, in the mouth of the pipe at pixel 195 to 240, or below the picture. -/
def lastWide : List Box := [lastBox [(0x0E, .set [8]), (0x6DE, .set [0])],
  lastBox [(0x0E, .set [2]), (0x1D, .set [0]), (0xB5, .set [1]), (0x6DE, .set [0xA0, 0]), (0x6D, .set [0]), (0x86, spanSet 195 46)], lastBox [(0x0E, .set [6])]]

theorem wide_clear (r : Ram) (m : roomWide.Mem r) : Clear r :=
  (clear_iff (show clearTie roomWide.rels[7]! = true by native_decide) r).1 (m.rel 7 (by native_decide))

def takeWide : Joint roomWide :=
  ((resetJoint roomWide wide_reset).seq (digitsJoint roomWide wide_less (by decide) true fun _ => wide_clear) fun _ => trivial).rooted 0xF7

/-- The cuts: the test of `$787`, the unit taken, the return of `RunGameTimer`. -/
def wideTail : List (Station roomWide) :=
  [(.opt, forkJoint roomWide wide_limits 0xB764 clockAlts fun r _ => clockAlts_cover r, tailed), (.opt, takeWide, tailed),
    (.must, markJointAt roomWide wide_limits 0xAF38, tailed)]

set_option maxRecDepth 100000 in
theorem wide_tail_ok : roomWide.tripOk wideTailHints none none tailed (cuts2 wideTail) lastWide [] = true := by native_decide

end Smb.Level.Room
