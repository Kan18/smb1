import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first01 : exitOk arrival base 122 0 1 = true := by native_decide
theorem checked01A : riseOk arrival base 0 210 0 1 = true := by native_decide

end Smb.Bound.Sweep.Rise
