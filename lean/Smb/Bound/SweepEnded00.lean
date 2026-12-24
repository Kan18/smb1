import Smb.Bound.SweepEndedOrder

namespace Smb.Bound.Sweep.Ended

theorem screens00 : ((screens 0).take 16).all (overOk (overs 0)) = true := by native_decide

end Smb.Bound.Sweep.Ended
