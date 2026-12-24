import Smb.Level.Surface.StrollStairs

/-! # From the pole into the stairs, and through them: the push at rest (see `StrollStairs`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem stair_push1 : last.casesOk stairHints 0xB15A 0xB15D 0xF5 shoveRanges (stairPush 1) = true := by native_decide

end Smb.Level.Surface.Home
