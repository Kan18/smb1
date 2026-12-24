import Smb.Level.Surface.StrollCuts

/-! # The second half of a frame of the walk to the castle at any height (see `StrollCuts`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stroll_tail_ok : last.tripOk strollTailHints none none strollTail tailCutsA lastStroll [] = true := by native_decide

end Smb.Level.Surface.Home
