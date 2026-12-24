import Smb.Bound.SweepProfile
import Smb.Bound.SweepHint161
import Smb.Bound.SweepHint162

/-! Every ready handler in [161,162) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check162 :
    batch (profile phased 45000 playKeys) preControl at162 1 at161 = true := by
  native_decide

#print axioms check162
end Smb.Bound.Sweep.Batches
