import Smb.Bound.SweepFellOrder

namespace Smb.Bound.Sweep.Fell

theorem low0 : ([0, 1] : List UInt8).all (downOk 0 true) = true := by native_decide
theorem high0 : ([0, 1] : List UInt8).all (downOk 0 false) = true := by native_decide

end Smb.Bound.Sweep.Fell
