import Smb.Bound.SweepProfile
import Smb.Bound.SweepHint162
import Smb.Bound.SweepHint163

/-! Every ready handler in [162,163) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check163 :
    batch (profile phased 45000 playKeys) preControl at163 1 at162 = true := by
  native_decide

#print axioms check163
end Smb.Bound.Sweep.Batches
