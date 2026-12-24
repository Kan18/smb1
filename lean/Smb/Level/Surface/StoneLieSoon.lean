import Smb.Level.Surface.StoneKit

/-! # The first half while he is hurt and does not move, in `soonV`, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem soon_lies : (Ways.lain.all fun d => half soonV acheHints soonK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_sizes : half soonV acheHints soonK.sizes poised (stSmart 1) = true := by native_decide

end Smb.Level.Surface.Stone
