import Smb.Bound.SweepFirstOrder

namespace Smb.Bound.Sweep.First

theorem checked1 : ((rows.drop 140).take 140).all (loadOk (settles rows)) = true := by native_decide

end Smb.Bound.Sweep.First
