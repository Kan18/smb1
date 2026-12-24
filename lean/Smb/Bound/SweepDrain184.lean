import Smb.Bound.SweepDrainCheck
import Smb.Bound.SweepHint163
import Smb.Bound.SweepHint184

/-! Discharge only rows whose entire RAM mask passes gameplay admission. -/
namespace Smb.Bound.Sweep.Batches

theorem drains184 : drain (profile phased 45000 playKeys) preControl enters at184 21 at163 = true := by
  native_decide

#print axioms drains184
end Smb.Bound.Sweep.Batches
