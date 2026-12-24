import Smb.Level.Surface.CastleStride

/-! # The second half of a frame of the walk (see `CastleStride`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_strideTail : last.tripOk wayTailHints none none strideTail tailCutsS lastWay [] = true := by native_decide

end Smb.Level.Surface.Home
