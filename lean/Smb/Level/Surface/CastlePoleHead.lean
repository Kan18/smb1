import Smb.Level.Surface.CastleStride

/-!
# The first half of a frame on the pole, with `$77F` and `$9F`

As `last_poleHead`, and his speed down is followed too: in the frame he comes off the pole on the block, his routine sets it to 0 (`drop_table`).
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

def dropHead : Follow := { held := 0x9F :: 0x77F :: wayHead.held }
def headCutsD : List (Play.Kind × Cut × Follow) := [(.must, pauseCut last.G, dropHead), (.gate, timersCut, dropHead), (.must, holdCut, dropHead)]
def dropWatch : List UInt16 := dropHead.held ++ slots
theorem drop_within : ((dropHead.cells ++ stWay.map (·.1)).all dropWatch.contains) = true := by native_decide

set_option maxRecDepth 100000 in
theorem last_dropStart : last.startOk dropWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_dropGate : last.gateOk frameHints dropWatch = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_dropHead : last.tripOk wayHeadHints (some (0xAEF6, lastWay)) none dropHead headCutsD [gateBox stWay] [] = true := by native_decide

/-- The last frame on the pole, over the block. -/
def lastGrab : UInt8 × UInt8 × UInt8 := (0x67, 2, 0xA0)
def dropCase (sc : Cells) (z : UInt8 × UInt8) : Cells × Cells := ((nextCase sc z lastGrab).1, (0x9F, .set [0]) :: nextPost z lastGrab)
def dropCases : List (Cells × Cells) := screens.flatMap fun sc => sizes.map (dropCase sc)
theorem drop_table : last.casesOk holdHints 0xB0E9 0xB15D 0xF5 holdRanges dropCases = true := by native_decide

end Smb.Level.Surface.Home
