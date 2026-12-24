import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first11 : exitOk arrival base 122 1 1 = true := by native_decide
theorem checked11A : riseOk arrival base 0 210 1 1 = true := by native_decide

end Smb.Bound.Sweep.Rise
