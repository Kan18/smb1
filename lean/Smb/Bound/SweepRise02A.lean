import Smb.Bound.SweepRiseMasks

namespace Smb.Bound.Sweep.Rise

theorem first02 : exitOk arrival base 122 0 2 = true := by native_decide
theorem checked02A : riseOk arrival base 0 210 0 2 = true := by native_decide

end Smb.Bound.Sweep.Rise
