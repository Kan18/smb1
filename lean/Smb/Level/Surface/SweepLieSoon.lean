import Smb.Level.Surface.SweepKit

/-! # The first half while he is hurt and does not move, in `soonV`, with row 7 of the columns 200 to 203 held (see SweepKit.lean) -/
namespace Smb.Level.Surface.Sweep
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem soon_lies : (Ways.lain.all fun d => half soonV hurtH soonP.lies waiting (stLull d)) = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_sizes : half soonV hurtH soonP.sizes poised (stSmart 1) = true := by native_decide

end Smb.Level.Surface.Sweep
