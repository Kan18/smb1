import Smb.Bound.SweepEndedOrder

namespace Smb.Bound.Sweep.Ended

theorem screens50 : ((screens 5).take 16).all (overOk (overs 5)) = true := by native_decide

end Smb.Bound.Sweep.Ended
