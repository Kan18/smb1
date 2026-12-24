import Smb.Level.Surface.DueDock
import Smb.Level.Surface.DueLateA
import Smb.Level.Surface.DueLateB
import Smb.Level.Surface.DueWalkTail
import Smb.Level.Surface.DueNearTail
import Smb.Level.Surface.DueWalkHead
import Smb.Level.Surface.DueNearHead
import Smb.Level.Surface.DueWalkGate
import Smb.Level.Surface.DueNearGate

/-! # `Area.Due` for `dryWalk` and `dryNear`, and `dryNear`'s loader behind the end of the list -/
namespace Smb.Level.Surface.Due
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Stride

theorem walk_due : dryWalk.Due dryWalkKit := ⟨dryWalk_start, dryWalk_gate, Area.routine dryWalk_loader, dryWalk_low, dryWalk_tail, dryWalk_head⟩
theorem near_due : dryNear.Due dryNearKit := ⟨dryNear_start, dryNear_gate, Area.routine dryNear_loader, dryNear_low, dryNear_tail, dryNear_head⟩

theorem late_all : (dryNear.late afterCases).Loads := late_loads fun cs h => by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  have hc := List.mem_range.1 hc
  have ok : lateOk (202 + c) t = true := by
    by_cases l : c < 13
    · have := List.all_eq_true.1 (List.all_eq_true.1 lateA c (List.mem_range.2 l)) t ht
      rwa [Nat.zero_add] at this
    · have := List.all_eq_true.1 (List.all_eq_true.1 lateB (c - 13) (List.mem_range.2 (by omega))) t ht
      rwa [show 13 + (c - 13) = c by omega] at this
  exact Area.loads ok

#print axioms walk_due
#print axioms near_due
#print axioms late_all

end Smb.Level.Surface.Due
