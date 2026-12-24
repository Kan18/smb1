import Smb.Level.Surface.StrollCuts

/-! # The first half of a frame of the walk to the castle at any height (see `StrollCuts`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stroll_head : last.tripOk strollHeadHints (some (0xAEF6, lastStroll)) none strollHead headCutsA [gateBox stStroll] [] = true := by native_decide

end Smb.Level.Surface.Home
