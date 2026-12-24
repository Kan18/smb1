import Smb.Bound.SweepZone
import Smb.Bound.SweepLateHint503
import Smb.Bound.SweepLateHint511
import Smb.Bound.SweepStreamDemo

namespace Smb.Bound.Sweep.Late

theorem time511 : advancesStream masks front511 8 front503 = true := by
  native_decide

#print axioms time511

end Smb.Bound.Sweep.Late
