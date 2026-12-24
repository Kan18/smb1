import Smb.Bound.SweepFirstOrder

namespace Smb.Bound.Sweep.First

theorem checked5 : (rows.drop 700).all (loadOk (settles rows)) = true := by native_decide

end Smb.Bound.Sweep.First
