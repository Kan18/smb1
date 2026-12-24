import Smb.Level.Surface.StoneKit

/-! # The first half while he is hurt and does not move, in `lastV`, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem last_lies : (Ways.lain.all fun d => half lastV hurtHints lastK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_sizes : half lastV hurtHints lastK.sizes poised (stSmart 1) = true := by native_decide

end Smb.Level.Surface.Stone
