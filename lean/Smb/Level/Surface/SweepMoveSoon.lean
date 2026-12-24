import Smb.Level.Surface.SweepKit

/-! # The first half while he is hurt and moves, in `soonV`, with row 7 of the columns 200 to 203 held (see SweepKit.lean) -/
namespace Smb.Level.Surface.Sweep
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem soon_moves : half soonV hurtH soonP.moves poised (stSmart 0) = true := by native_decide

end Smb.Level.Surface.Sweep
