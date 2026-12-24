import Smb.Bound.SweepSeal
import Smb.Bound.SweepHint144
import Smb.Bound.SweepHint161

/-! Every ready handler in [144,161) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check161 :
    batch (policy 45000 [0x770,0x772,0x73c,0x71e,0x7a0,0x77f,0xe,0x77a,0x7a2,0x773]) preControl at161 17 at144 = true := by
  native_decide

#print axioms check161
end Smb.Bound.Sweep.Batches
