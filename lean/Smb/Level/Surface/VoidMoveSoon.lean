import Smb.Level.Surface.VoidWayHints

/-! # The first half while he is hurt, in `soonV`: he moves -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem soon_moves : soonK.half acheHints soonK.moves poised (stSmart 0) = true := by native_decide

end Smb.Level.Surface.Void
