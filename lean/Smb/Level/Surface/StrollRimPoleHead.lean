import Smb.Level.Surface.StrollRimPole

/-! # The first half of a frame on the pole, the screen's left edge from `$B68` to `$B6A` (see `StrollRimPole`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem rim_head : last.tripOk poleHeadHints5 (some (0xAEF6, lastClear)) none poleHead5 headCutsRim [gateBox stClear] [] = true := by native_decide

end Smb.Level.Surface.Home
