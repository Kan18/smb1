import Smb.Level.Surface.Last

/-! # The checks of the frames of the walk to the castle (see `Last`) -/
namespace Smb.Level.Surface
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem last_walkHead : last.tripOk (lastHints ++ pole ++ stroll) (some (0xAEF6, lastWalk)) none walk5 (cuts2 walkHead) [gateBox stWalk] [] = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_walkTail : last.tripOk (tailHints ++ "\ntrack e\ntrack 746\n" ++ stroll ++ slide) none none walk5 (cuts2 walkEnd) lastWalk [] = true := by native_decide

end Smb.Level.Surface
