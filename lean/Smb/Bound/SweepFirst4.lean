import Smb.Bound.SweepFirstOrder

namespace Smb.Bound.Sweep.First

theorem checked4 : ((rows.drop 560).take 140).all (loadOk (settles rows)) = true := by native_decide

end Smb.Bound.Sweep.First
