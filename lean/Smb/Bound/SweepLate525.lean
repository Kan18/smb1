import Smb.Bound.SweepZone
import Smb.Bound.SweepLateHint522
import Smb.Bound.SweepLateHint525
import Smb.Bound.SweepStreamDemo

namespace Smb.Bound.Sweep.Late

theorem time525 : advancesStream masks front525 3 front522 = true := by
  native_decide

#print axioms time525

end Smb.Bound.Sweep.Late
