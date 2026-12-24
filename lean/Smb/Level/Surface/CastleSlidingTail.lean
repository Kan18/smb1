import Smb.Level.Surface.CastleSliding

/-! # The second half of a frame of the slide (see `CastleSliding`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_slidTail : last.tripOk slidTailHints none none slidTail tailCutsD4 lastSlid [] = true := by native_decide

end Smb.Level.Surface.Home
