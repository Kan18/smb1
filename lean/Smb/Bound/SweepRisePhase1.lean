import Smb.Bound.SweepRisePhaseOrder

namespace Smb.Bound.Sweep.Rise

theorem unrisen1 : (unrisen.drop 50).all earlyPhases = true := by native_decide

end Smb.Bound.Sweep.Rise
