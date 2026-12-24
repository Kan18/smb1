import Smb.Bound.SweepSeal
import Smb.Bound.SweepHint064
import Smb.Bound.SweepHint080

/-! Every ready handler in [64,80) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check080 :
    batch (policy 45000 [0x770,0x772,0x73c,0x71e,0x7a0,0x77f,0xe,0x77a,0x7a2,0x773]) preControl at080 16 at064 = true := by
  native_decide

#print axioms check080
end Smb.Bound.Sweep.Batches
