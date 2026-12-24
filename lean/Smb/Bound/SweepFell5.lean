import Smb.Bound.SweepFellOrder

namespace Smb.Bound.Sweep.Fell

theorem low5 : ([0, 1] : List UInt8).all (downOk 5 true) = true := by native_decide
theorem high5 : ([0, 1] : List UInt8).all (downOk 5 false) = true := by native_decide

end Smb.Bound.Sweep.Fell
