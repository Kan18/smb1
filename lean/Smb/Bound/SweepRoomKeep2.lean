import Smb.Bound.SweepRoomKeepOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem kept4 : keepsPart base 4 = true := by native_decide
theorem kept5 : keepsPart base 5 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
