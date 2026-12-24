import Smb.Bound.SweepTitlesOrder

namespace Smb.Bound.Sweep.Titles

theorem demo1 : ((rows.filter fun x => x.1 == 0).all fun x => demoOk 1 x.2) = true := by native_decide

end Smb.Bound.Sweep.Titles
