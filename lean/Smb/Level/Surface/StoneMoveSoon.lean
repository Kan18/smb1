import Smb.Level.Surface.StoneKit

/-! # The first half while he is hurt and moves, in `soonV`, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem soon_moves : half soonV acheHints soonK.moves poised (stSmart 0) = true := by native_decide

end Smb.Level.Surface.Stone
