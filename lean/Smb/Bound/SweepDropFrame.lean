import Smb.Bound.SweepDropOrder
import Smb.Level.Play.Checks

/-! The frame of a death in the bonus room under the area's condition, for what the masks do not say: the buffers, and what a pause keeps. -/
namespace Smb.Bound.Sweep.Drop
open Smb.Abs Smb.Plan Smb.Level Smb.Level.Pipe Smb.Level.Play

/-- `held` with no way out: the frame of a death does not come to the side pipe. -/
def shut : Area := { held with leaves := [] }

/-- What a pause leaves alone. -/
def dropMode : Smb.Sum.Follow := { held := [0x0E, 0x757, 0x1FD, 0x759, 0x762, 0x77A] }

theorem drop_begin : shut.startOk (watched [(0x0E, .set [6])] dropMode) = true := by native_decide

set_option maxRecDepth 100000 in
theorem drop_frame : shut.frameOk frameHints [(0x0E, .set [6])] dropMode [] = true := by native_decide

end Smb.Bound.Sweep.Drop
