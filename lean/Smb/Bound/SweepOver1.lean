import Smb.Bound.SweepOverMasks

namespace Smb.Bound.Sweep.Over

theorem screens1 : (screens.drop 16).all (overOk overs) = true := by native_decide

end Smb.Bound.Sweep.Over
