import Smb.Level.Play.Probed
import Smb.Level.Play.EarlyWalk
import Smb.Level.Play.PipeCapData
import Smb.Level.Play.PipeLoaderData
import Smb.Level.Play.PipeHintsData

/-!
# 1-1's main area once the bonus pipe can be on the screen: the checks

`$10` can be in `$649` only and `$11` in `$64A` only. `$DEFA`, where the entry into a pipe starts, is no stop, so a frame
that got there would fail the check; the cut at the right foot's probe leaves none. See `Smb.Level.Pipe.Through`.
-/
namespace Smb.Level.Pipe
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

def cap : Area := .ofText pipeCapText

def loaderHints : String := earlyLoaderHints ++ pipeLoaderHints

set_option maxRecDepth 100000 in
theorem cap_loader : cap.routineOk loaderHints 0xAF92 0xF9 = true := by native_decide
theorem cap_limits : cap.limitsOk = true := by native_decide
theorem cap_move : cap.moveOk frameHints = true := by native_decide
theorem cap_push : cap.pushOk = true := by native_decide
theorem cap_keeps : cap.loadKeeps loadMore = true := by native_decide
theorem cap_leaves : cap.leaves = [] := by native_decide
theorem cap_last : cap.lastCol = 202 := by native_decide
theorem cap_foot : cap.free Probe.used = true := by native_decide
theorem cap_loads : cap.loadFits 11 = true := by native_decide
set_option maxRecDepth 100000 in
theorem cap_start : cap.startOk (Play.watched normalStart beforeMove) = true := by native_decide

set_option maxRecDepth 100000 in
theorem cap_frame : cap.frameOk (walkHints ++ pipeHints) normalStart beforeMove
    [(moveCut cap.G, colliding), (probeCut cap.G, colliding), (pushCut, colliding), (markCut, afterMove),
      (loadCut cap.G cap.ext[0]!, afterMove)] = true := by native_decide

end Smb.Level.Pipe
