import Smb.Bound.SweepZone
import Smb.Bound.SweepLateHint491
import Smb.Bound.SweepLateHint503
import Smb.Bound.SweepDemo

namespace Smb.Bound.Sweep.Late

theorem time503 : advancesDemo masks front503 12 front491 = true := by
  native_decide

#print axioms time503

end Smb.Bound.Sweep.Late
