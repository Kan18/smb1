import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first10 : exitOk arrival base 122 1 0 = true := by native_decide
theorem checked10A : riseOk arrival base 0 210 1 0 = true := by native_decide

end Smb.Bound.Sweep.Rise
