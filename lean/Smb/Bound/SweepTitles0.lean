import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem checked0 : ((rows.drop 0).take 10).all titleOk = true := by native_decide

end Smb.Bound.Sweep.Titles
