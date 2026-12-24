import Smb.Bound.SweepRisePhaseOrder

namespace Smb.Bound.Sweep.Rise

theorem counted_rows : base.all countedRow = true := by native_decide
theorem exitPhased : exitPhases = true := by native_decide
theorem unrisen0 : (unrisen.take 50).all earlyPhases = true := by native_decide

end Smb.Bound.Sweep.Rise
