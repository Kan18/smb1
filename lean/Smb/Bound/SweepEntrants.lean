import Smb.Bound.SweepHint163
import Smb.Bound.SweepPose

/-! # At the fast cut: check every possible control row, not one witness. -/
namespace Smb.Bound.Sweep.Batches

def fastClock : Layout := [(0x77F,1),(0x776,0),(0x6E0,2)]

theorem entrants : at163.ready.all (whenControl enters) = true := by native_decide

theorem clocks : at163.ready.all (whenControl (fun s => exactly s fastClock)) = true := by
  native_decide

/-- Non-vacuity of the *mask filter*. Actual reachability is a
different property, provided by the replay and never assumed here. -/
theorem rows : (at163.ready.filter fun s => !preControl s).length = 8 := by native_decide

#print axioms entrants
#print axioms clocks
end Smb.Bound.Sweep.Batches
