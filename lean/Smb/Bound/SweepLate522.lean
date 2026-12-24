import Smb.Bound.SweepZone
import Smb.Bound.SweepLateHint519
import Smb.Bound.SweepLateHint522
import Smb.Bound.SweepStreamDemo

namespace Smb.Bound.Sweep.Late

theorem time522 : advancesStream masks front522 3 front519 = true := by
  native_decide

#print axioms time522

end Smb.Bound.Sweep.Late
