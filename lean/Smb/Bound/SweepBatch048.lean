import Smb.Bound.SweepSeal
import Smb.Bound.SweepHint032
import Smb.Bound.SweepHint048

/-! Every ready handler in [32,48) is checked. Preserve the delayed layer. -/
namespace Smb.Bound.Sweep.Batches

theorem check048 :
    batch (policy 45000 [0x770,0x772,0x73c,0x71e,0x7a0,0x77f,0xe,0x77a,0x7a2,0x773]) preControl at048 16 at032 = true := by
  native_decide

#print axioms check048
end Smb.Bound.Sweep.Batches
