import Smb.Level.Surface.SweepKit

/-! # The second half, with row 7 of the columns 200 to 203 held (see SweepKit.lean) -/
namespace Smb.Level.Surface.Sweep
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem sweep_tail : tailOk tailH = true := by native_decide

end Smb.Level.Surface.Sweep
