import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem checked1 : ((rows.drop 10).take 10).all titleOk = true := by native_decide

end Smb.Bound.Sweep.Titles
