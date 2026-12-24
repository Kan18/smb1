import Smb.Bound.SweepSeal
import Smb.Bound.SweepHint096
import Smb.Bound.SweepHint112

/-! Every ready handler in [96,112) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check112 :
    batch (policy 45000 [0x770,0x772,0x73c,0x71e,0x7a0,0x77f,0xe,0x77a,0x7a2,0x773]) preControl at112 16 at096 = true := by
  native_decide

#print axioms check112
end Smb.Bound.Sweep.Batches
