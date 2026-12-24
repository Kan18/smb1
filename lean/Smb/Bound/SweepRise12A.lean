import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first12 : exitOk arrival base 122 1 2 = true := by native_decide
theorem checked12A : riseOk arrival base 0 210 1 2 = true := by native_decide

end Smb.Bound.Sweep.Rise
