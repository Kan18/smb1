import Smb.Level.Surface.StrollStairsSlots

/-! # The second half of a frame from the pole into the stairs: slot 2 (see `StrollStairsSlots`) -/
namespace Smb.Level.Surface.Home

set_option maxRecDepth 100000 in
theorem back_slot2 : SlotOk 2 := by native_decide

end Smb.Level.Surface.Home
