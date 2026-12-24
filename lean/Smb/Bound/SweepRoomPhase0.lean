import Smb.Bound.SweepRoomPhaseOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem tocksPhased : tocksOk = true := by native_decide
theorem phased0 : phasesPart (phaseRows base) 0 = true := by native_decide
theorem phased1 : phasesPart (phaseRows base) 1 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
