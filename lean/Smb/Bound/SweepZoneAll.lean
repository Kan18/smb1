import Smb.Bound.SweepZone000
import Smb.Bound.SweepZone001
import Smb.Bound.SweepZone002
import Smb.Bound.SweepZone003
import Smb.Bound.SweepZone004
import Smb.Bound.SweepZone005
import Smb.Bound.SweepZone006
import Smb.Bound.SweepZone007
import Smb.Bound.SweepZone008

namespace Smb.Bound.Sweep.Late

theorem valid : closesAll lateZone handed masks masks = true :=
  (join_closes checked000 (join_closes checked001 (join_closes checked002 (join_closes checked003 (join_closes checked004 (join_closes checked005 (join_closes checked006 (join_closes checked007 checked008))))))))

#print axioms valid

end Smb.Bound.Sweep.Late
