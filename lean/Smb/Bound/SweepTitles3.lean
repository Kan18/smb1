import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem checked3 : ((rows.drop 30).take 10).all titleOk = true := by native_decide

end Smb.Bound.Sweep.Titles
