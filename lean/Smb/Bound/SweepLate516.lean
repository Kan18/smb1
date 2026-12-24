import Smb.Bound.SweepZone
import Smb.Bound.SweepLateHint511
import Smb.Bound.SweepLateHint516
import Smb.Bound.SweepStreamDemo

namespace Smb.Bound.Sweep.Late

theorem time516 : advancesStream masks front516 5 front511 = true := by
  native_decide

#print axioms time516

end Smb.Bound.Sweep.Late
