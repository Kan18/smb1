import Smb.Level.Surface.StoneKit

/-! # The first half from normal control, in `soonV`, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem soon_plays : half soonV playHints soonK.plays poised st8 = true := by native_decide

end Smb.Level.Surface.Stone
