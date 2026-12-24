import Smb.Level.Surface.StrollStairsSlots

/-! # The second half of a frame from the pole into the stairs, but for the loop over the enemies (see `StrollStairsSlots`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem back_rest : last.tripOk backTailHints none none backTail tailCutsLoop lastBack [] = true := by native_decide

end Smb.Level.Surface.Home
