import Smb.Level.Surface.StrollHeld

/-! # The first half of a frame with the screen's left edge from `$B6B` to `$B7B` (see `StrollHeld`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem held_head : last.tripOk poleHeadHints5 (some (0xAEF6, lastClear)) none poleHead5 headCutsHeld [gateBox stClear] [] = true := by native_decide

end Smb.Level.Surface.Home
