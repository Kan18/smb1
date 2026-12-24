import Smb.Bound.SweepRoomTurnOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem firstTurned : firstTurns = true := by native_decide
theorem turned6 : turnsPart base 6 = true := by native_decide
theorem turned7 : turnsPart base 7 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
