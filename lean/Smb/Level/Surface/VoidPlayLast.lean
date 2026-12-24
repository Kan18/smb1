import Smb.Level.Surface.VoidWay

/-! # The first half from normal control, in `lastV` -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem last_plays : lastK.half wayHints lastK.plays poised st8 = true := by native_decide

end Smb.Level.Surface.Void
