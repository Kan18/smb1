import Smb.Level.Surface.StoneKit

/-! # The second half, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem stone_tail : tailOk tailHint = true := by native_decide

end Smb.Level.Surface.Stone
