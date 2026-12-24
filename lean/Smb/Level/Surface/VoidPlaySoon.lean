import Smb.Level.Surface.VoidWayHints

/-! # The first half from normal control, in `soonV` -/
namespace Smb.Level.Surface.Void
open Smb.Sum Smb.Level.Play Bed

set_option maxRecDepth 100000 in
theorem soon_plays : soonK.half playHints soonK.plays poised st8 = true := by native_decide

end Smb.Level.Surface.Void
