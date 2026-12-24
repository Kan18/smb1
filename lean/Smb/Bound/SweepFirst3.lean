import Smb.Bound.SweepFirstOrder

namespace Smb.Bound.Sweep.First

theorem checked3 : ((rows.drop 420).take 140).all (loadOk (settles rows)) = true := by native_decide

end Smb.Bound.Sweep.First
