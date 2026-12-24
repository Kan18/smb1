import Smb.Bound.SweepRoomKeepOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem firstKept : firstKeeps = true := by native_decide
theorem takesKept : takesOk = true := by native_decide
theorem kept0 : keepsPart base 0 = true := by native_decide
theorem kept1 : keepsPart base 1 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
