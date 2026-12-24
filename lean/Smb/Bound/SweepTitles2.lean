import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem checked2 : ((rows.drop 20).take 10).all titleOk = true := by native_decide

end Smb.Bound.Sweep.Titles
