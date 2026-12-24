import Smb.Level.Surface.StrollClear

/-! # The second half of a frame on the clear way to the castle (see `StrollClear`) -/
namespace Smb.Level.Surface.Home
open Smb.Sum Smb.Level.Play

set_option maxRecDepth 100000 in
theorem clear_tail : last.tripOk clearTailHints none none clearTail tailCutsC lastClear [] = true := by native_decide

end Smb.Level.Surface.Home
