import Smb.Bound.SweepSeal
import Smb.Bound.SweepHint016
import Smb.Bound.SweepHint032

/-! Every ready handler in [16,32) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check032 :
    batch (policy 45000 [0x770,0x772,0x73c,0x71e,0x7a0,0x77f,0xe,0x77a,0x7a2,0x773]) preControl at032 16 at016 = true := by
  native_decide

#print axioms check032
end Smb.Bound.Sweep.Batches
