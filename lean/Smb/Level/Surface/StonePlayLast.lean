import Smb.Level.Surface.StoneKit

/-! # The first half from normal control, in `lastV`, with the stairs held (see StoneKit.lean) -/
namespace Smb.Level.Surface.Stone
open Smb.Sum Smb.Level.Play Bed Void

set_option maxRecDepth 100000 in
theorem last_plays : half lastV wayHints lastK.plays poised st8 = true := by native_decide

end Smb.Level.Surface.Stone
