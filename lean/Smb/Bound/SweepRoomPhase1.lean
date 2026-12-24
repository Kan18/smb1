import Smb.Bound.SweepRoomPhaseOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem phased2 : phasesPart (phaseRows base) 2 = true := by native_decide
theorem phased3 : phasesPart (phaseRows base) 3 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
