import Smb.Level.Surface.CastleWay

/-! # The second half of a frame on the pole that keeps the map (see `CastleWay`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_wayTail : last.tripOk wayTailHints none none wayTail tailCutsW lastWay [] = true := by native_decide

end Smb.Level.Surface.Home
