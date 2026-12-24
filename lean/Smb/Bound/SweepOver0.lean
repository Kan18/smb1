import Smb.Bound.SweepOverMasks

namespace Smb.Bound.Sweep.Over

theorem screens0 : ((screens.drop 0).take 16).all (overOk overs) = true := by native_decide

end Smb.Bound.Sweep.Over
