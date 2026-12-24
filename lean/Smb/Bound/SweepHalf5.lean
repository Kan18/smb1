import Smb.Bound.SweepHalfMasks

namespace Smb.Bound.Sweep.HalfLoad

theorem checked5 : rest5.all (halfRowOk arrival rows) = true := by native_decide

/-- The run that clears the level and starts the load. -/
theorem started : sweeps (paysHalf arrival rows 154) halfOrd 60000 halved = true := by native_decide

end Smb.Bound.Sweep.HalfLoad
