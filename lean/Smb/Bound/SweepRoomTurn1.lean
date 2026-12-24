import Smb.Bound.SweepRoomTurnOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem turned2 : turnsPart base 2 = true := by native_decide
theorem turned3 : turnsPart base 3 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
