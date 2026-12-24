import Smb.Bound.SweepHalf0
import Smb.Bound.SweepHalf1
import Smb.Bound.SweepHalf2
import Smb.Bound.SweepHalf3
import Smb.Bound.SweepHalf4
import Smb.Bound.SweepHalf5

namespace Smb.Bound.Sweep.HalfLoad

theorem valid : rows.all (halfRowOk arrival rows) = true :=
  join checked0 (join checked1 (join checked2 (join checked3 (join checked4 checked5))))

#print axioms valid
#print axioms started

end Smb.Bound.Sweep.HalfLoad
