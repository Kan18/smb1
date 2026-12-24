import Smb.Bound.SweepOverMasks

namespace Smb.Bound.Sweep.Over

theorem titles1 : ((titles.drop 16).take 16).all (clockOk titles news) = true := by native_decide

end Smb.Bound.Sweep.Over
