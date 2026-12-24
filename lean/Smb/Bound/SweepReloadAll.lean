import Smb.Bound.SweepReload0
import Smb.Bound.SweepReload1
import Smb.Bound.SweepReload2
import Smb.Bound.SweepReload3
import Smb.Bound.SweepReload4
import Smb.Bound.SweepReload5

namespace Smb.Bound.Sweep.Reload

theorem valid : rows.all (rowOk rows) = true :=
  join checked0 (join checked1 (join checked2 (join checked3 (join checked4 checked5))))

#print axioms valid

end Smb.Bound.Sweep.Reload
