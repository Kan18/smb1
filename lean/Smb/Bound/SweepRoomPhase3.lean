import Smb.Bound.SweepRoomPhaseOrder
import Smb.Bound.SweepRoomMasks

namespace Smb.Bound.Sweep.RoomLoad

theorem phased6 : phasesPart (phaseRows base) 6 = true := by native_decide
theorem phased7 : phasesPart (phaseRows base) 7 = true := by native_decide

end Smb.Bound.Sweep.RoomLoad
