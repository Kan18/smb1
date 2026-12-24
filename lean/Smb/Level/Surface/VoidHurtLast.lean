import Smb.Level.Surface.VoidWay

/-! # The first half while he is hurt, in `lastV` -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem last_lies : (Ways.lain.all fun d => lastK.half hurtHints lastK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_sizes : lastK.half hurtHints lastK.sizes poised (stSmart 1) = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_moves : lastK.half hurtHints lastK.moves poised (stSmart 0) = true := by native_decide

end Smb.Level.Surface.Void
