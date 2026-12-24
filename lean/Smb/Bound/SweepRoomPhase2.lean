import Smb.Bound.SweepRoomPhaseOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem phased4 : phasesPart (phaseRows base) 4 = true := by native_decide
theorem phased5 : phasesPart (phaseRows base) 5 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
