import Smb.Level.Surface.Near
import Smb.Level.Surface.LastData
import Smb.Level.Play.ClockArea

/-!
# 1-1's surface at the end of the level

`last` is `near`, but Mario may touch the flagpole, slide down and walk to the castle: `$0E` is 3 to 6 or 8 to `$C`, `$1D` is 0 to 3,
and nothing is said of the star flag's task `$746`. The text comes from `tools/sum/gen/area_last.py`.

A frame is checked in two halves, as in `Play/Route.lean`, with no way out to a death or a change of area. `roamHead` is for `$0E`
not 3, 5 or 6: the cut `sinkJoint` keeps the frames in which he starts down a pipe apart, so at the enemies either `$0E` is not 3 or the
count `$6DE` is `$30` and `$1D` at most 2 (`lastRoam`). The mark at `$DE73`, where the pole sets `$0E` to 4, is there because the boxes at
the enemies are joined whatever `$0E` is: he can start down a pipe and touch the pole in one frame. `walkHead` is for `$0E = 5` with `$746` at most 4: there the game timer does
not run, and the time-up flag `$759` stays. `$30` to `$32` are below `$30` there: coins out of blocks, no hammers, so nothing can hurt him.

The hints `pole` keep the pole's tiles `$24` and `$25` (only in column 6 of the buffer) apart from the others. They are solid, so he cannot bump
such a block, and `$3E8`, `$3E9` never hold them. As in `pipeHints`, the box has to say which cell was read, since the tile is read again.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def last : Area := .ofText lastText

set_option maxRecDepth 100000 in
theorem last_loader : last.routineOk nearLoaderHints 0xAF92 0xF9 = true := by native_decide
theorem last_limits : last.limitsOk = true := by native_decide
theorem last_loads : last.loadFits 0xFF = true := by native_decide
theorem last_scroll : last.free Scroll.moved = true := by native_decide
theorem last_puts : last.puts sinkCells = true := by native_decide
theorem last_spec : last.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem last_low : (gAt last.G 0x778).sub (.set ((List.range 0x80).map Nat.toUInt8)) = true := by native_decide
theorem near_last_area : near.widensTo last = true := by native_decide

/-- What the loader leaves alone, of the cells that are followed. -/
def lastCells : List UInt16 := [0x0E, 0x1D, 0x30, 0x31, 0x32, 0x6DE, 0x746, 0x759]
theorem last_keeps : last.loadKeeps lastCells = true := by native_decide

def lastLoadJ : Joint last :=
  loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) lastCells last_keeps

/-! ## Before the end of the slide -/

/-- `$0E` does not get 3, but at the cut of the pipe. -/
def roam : Follow := { held := [], loose := [(0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC])] }
/-- At the enemies and behind them. -/
def roamTail : Follow := { held := [0x6DE], loose := [(0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC]), (0x1D, .set [0, 1, 2])] }
def stRoam : Cells := [(0x0E, .set [4, 8, 9, 0xA, 0xB, 0xC]), (0x746, .set [0])]

/-- At the enemies, with `lo` known of the cells below the stack and `hi` of those above it. -/
def midBox (lo hi : Cells) : Box :=
  { extEntry 0xAEF6 0xF9 with cells := lo ++ [(0x1FA, .set [0x77]), (0x1FB, .set [0x81]), (0x1FC, .set [0x10, 0x11, 0x14, 0x15]), (0x340, .set [0])] ++
      hi ++ [(0x773, .set [0, 6])] }

def lastRoam : List Box := [midBox [(0x0E, .set [4, 5, 6, 8, 9, 0xA, 0xB, 0xC])] [], midBox [(0x0E, .set [3]), (0x1D, .set [0, 1, 2])] [(0x6DE, .set [0x30])]]

def roamHead : List (Station last) :=
  [(.must, pauseJoint last last_limits, roam), (.gate, markJointAt last last_limits 0x8175, roam),
    (.opt, scrollJoint last last_limits last_scroll, roam), (.opt, sinkJoint last last_limits last_puts, roam),
    (.opt, markJointAt last last_limits 0xDE73, roam)]
def roamEnd : List (Station last) := [(.must, lastLoadJ, roamTail)]

/-! ## The walk to the castle -/

/-- Coins out of blocks, no hammers. -/
def slotCells : Cells := slots.map fun a => (a, slotBound)
def walk5 : Follow := { held := [0x759], loose := [(0x0E, .set [5, 6])] }
def stWalk : Cells := (0x0E, .set [5]) :: slotCells ++ [(0x746, .set [0, 1, 2, 3, 4])]
def lastWalk : List Box := [midBox ((0x0E, .set [5, 6]) :: slotCells) []]

def walkHead : List (Station last) :=
  [(.must, pauseJoint last last_limits, walk5), (.gate, markJointAt last last_limits 0x8175, walk5), (.opt, scrollJoint last last_limits last_scroll, walk5)]
def walkEnd : List (Station last) := [(.must, lastLoadJ, walk5)]

theorem last_start : last.startOk lastCells = true := by native_decide
theorem last_gate : last.gateOk headHints lastCells = true := by native_decide

def lastHints : String := headHints ++ "\ntrack 1d\ntrack 746\n"

/-- The pole's tiles in the buffer's column 6, apart from the others, wherever a tile is looked up. -/
def pole : String := "\n" ++
  "splitab e41d e41e 10 12 23 24 25 26\nsplitcb 3 e41f e431 10 12 23 24 25 26\nsplitab e431 e431 10 12 23 24 25 26\n" ++
  "splitab dcc4 dcf6 10 12 23 24 25 26\nsplitab df8f dfb8 10 12 23 24 25 26\ntrack 506\ntrack 516\ntrack 526\ntrack 536\n" ++
  "track 546\ntrack 556\ntrack 566\ntrack 576\ntrack 586\ntrack 596\ntrack 5a6\ntrack 5b6\ntrack 5c6\nsplitcb 6 e40b e431 6 7\n" ++
  "splitcb 6 dcc4 dcf6 6 7\nsplitcb 6 df8f dfb8 6 7\nsplitcb 6 bced bd0d 6 7\nsplitcb 6 8a6b 8a6b 6 7\nsplitcb 6 8642 8642 6 7\n" ++
  "guard e41a e431 6 6 2\nguard dcc4 dcf6 6 6 2\nguard df8f dfb8 6 6 2\nguard bced bd0d 6 6 2\nguard 8a6b 8a6b 6 6 2\n" ++
  "guard 8642 8642 6 6 2\n"
/-- For the walk. -/
def stroll : String := "\ntrack b\ntrack 6fc\n"
/-- The end of the slide: `$0E` is known exactly there. -/
def slide : String := "\nsplitcr e b8aa b8b6\n"

end Smb.Level.Surface
