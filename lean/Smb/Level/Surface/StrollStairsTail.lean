import Smb.Level.Surface.StrollStairsSlot0
import Smb.Level.Surface.StrollStairsSlot1
import Smb.Level.Surface.StrollStairsSlot2
import Smb.Level.Surface.StrollStairsSlot3
import Smb.Level.Surface.StrollStairsSlot4
import Smb.Level.Surface.StrollStairsSlot5
import Smb.Level.Surface.StrollStairsRest

/-! # The second half of a frame from the pole into the stairs (see `StrollStairs`): the six slots together, and the rest -/
namespace Smb.Level.Surface.Home

theorem back_tail : TailOk where
  loop := ((((back_slot0.passes.trans back_slot1.passes).trans back_slot2.passes).trans back_slot3.passes).trans back_slot4.passes).trans back_slot5.passes
  rest := back_rest

end Smb.Level.Surface.Home
