import Smb.Bound.SweepFellOrder
import Smb.Level.Surface.NearKit
import Smb.Level.Surface.Last

/-!
# The frame of the death under the condition `last`, and the first runs of the load from page 0
-/
namespace Smb.Bound.Sweep.Fell
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play Smb.Level.Surface

/-- What a pause leaves alone. -/
def fellMode : Smb.Sum.Follow := { held := [0x0E, 0x71A, 0x71C, 0x757, 0x1FD, 0x759, 0x762, 0x77A] }

theorem fell_begin : Surface.last.startOk (watched [(0x0E, .set [6])] fellMode) = true := by native_decide

theorem downed_start : downed.startOk [0x0E, 0x71A, 0x757, 0x77A, 0x762, 0x759] = true := by native_decide

theorem downed_hear : hearOk downed frameHints = true := by native_decide

theorem started0 : sweeps (pays Reload.rows 154) halfOrd 60000 (lostNode 0 0) = true := by native_decide
theorem started5 : sweeps (paysOther otherRows 154) halfOrd 60000 (lostNode 0 5) = true := by native_decide

set_option maxRecDepth 100000 in
/-- For what the masks do not say: the buffers, and what a pause keeps. -/
theorem fell_frame : Surface.last.frameOk nearHints [(0x0E, .set [6])] fellMode [] = true := by native_decide

end Smb.Bound.Sweep.Fell
