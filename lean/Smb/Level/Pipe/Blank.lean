import Smb.Level.Play.Probed
import Smb.Level.Play.EarlyWalk
import Smb.Level.Play.PipeBlankData
import Smb.Level.Play.PipeLoaderData

/-!
# 1-1's main area before the level loader has drawn the bonus pipe: the checks

There is no `$10` or `$11` in the block buffer. The loader is checked only up to column 50; at column 51 it draws the pipe's
top. `$DEFA`, where the entry into a pipe starts, is no stop, so a frame that got there would fail the check. See
`Smb.Level.Pipe.Through`.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

/-- The area, with the level loader checked for the cases `cs` of its entry, not for one. -/
def withCases (A : Area) (cs : List Cells) : Area :=
  { A with ext := A.ext.map fun q => { q with entries := cs.map fun c => { extEntry 0x92B0 0xF7 with cells := c } } }

/-- The loader's column is at most 50: page 2 or less, or the first three columns of page 3. -/
def blankCases : List Cells :=
  [[(0x340, .set [0]), (0x725, .set [0, 1, 2])], [(0x340, .set [0]), (0x725, .set [3]), (0x726, .set [0, 1, 2])]]

def blank : Area := withCases (.ofText pipeBlankText) blankCases

/-- The two cases are kept apart by the page from the call to the loader's own cases. -/
def blankLoaderHints : String := earlyLoaderHints ++ pipeLoaderHints ++
  "\ncase 725=0,1,2\ncase 725=3 726=0,1,2\nsplitcr 725 af8f af92\nsplitcr 725 92b0 92c8\n"

set_option maxRecDepth 100000 in
theorem blank_loader : blank.routineOk blankLoaderHints 0xAF92 0xF9 = true := by native_decide
theorem blank_limits : blank.limitsOk = true := by native_decide
theorem blank_move : blank.moveOk frameHints = true := by native_decide
theorem blank_push : blank.pushOk = true := by native_decide
theorem blank_keeps : blank.loadKeeps loadMore = true := by native_decide
theorem blank_leaves : blank.leaves = [] := by native_decide
theorem blank_last : blank.lastCol = 202 := by native_decide
set_option maxRecDepth 100000 in
theorem blank_start : blank.startOk (Play.watched normalStart beforeMove) = true := by native_decide
theorem blank_loads : blankCases.all (fun c => blank.loadFitsAt (c.drop 1)) = true := by native_decide

set_option maxRecDepth 100000 in
theorem blank_frame : blank.frameOk walkHints normalStart beforeMove
    [(moveCut blank.G, colliding), (pushCut, colliding), (markCut, afterMove), (loadCut blank.G blank.ext[0]!, afterMove)] = true := by
  native_decide

end Smb.Level.Pipe
