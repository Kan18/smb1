import Smb.Level.Surface.SweepKit

/-! # The first half while he is hurt and does not move, in `lastV`, with row 7 of the columns 200 to 203 held (see SweepKit.lean) -/
namespace Smb.Level.Surface.Sweep
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem last_lies : (Ways.lain.all fun d => half lastV hurtH lastK.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_sizes : half lastV hurtH lastK.sizes poised (stSmart 1) = true := by native_decide

end Smb.Level.Surface.Sweep
