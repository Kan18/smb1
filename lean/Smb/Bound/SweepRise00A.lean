import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first00 : exitOk arrival base 122 0 0 = true := by native_decide
theorem checked00A : riseOk arrival base 0 210 0 0 = true := by native_decide

end Smb.Bound.Sweep.Rise
