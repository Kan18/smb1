import Smb.Bound.SweepRoomKeepOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem kept2 : keepsPart base 2 = true := by native_decide
theorem kept3 : keepsPart base 3 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
