import Smb.Level.Play.BounceLoad0

/-! # The checks of the level loader's tasks in `passing`, together (see `BounceLoad`) -/
namespace Smb.Level.Play.Bounce
open Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum

def laterTasks : List UInt8 := [1, 2, 3, 4, 5, 6, 7]
theorem later_ok : passing.loadOk loaderHints (laterTasks.map taskCase) = true := by native_decide
theorem full_ok : passing.loadOk loaderHints [fullCase] = true := by native_decide

/-- The loader's states, the area's relation 3, name the task. -/
theorem rows_task : (decide (3 < passing.rels.size) && passing.rels[3]!.rows.all fun row => row.any fun c => c.1 == 0x71F && c.2.sub (.set tasks)) = true := by native_decide

theorem passing_loads : passing.StepsLoad where
  task r m := by
    have h := rows_task
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨row, hr, k⟩ := (m.rel 3 h.1).1
    obtain ⟨c, hc, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.2 row hr)
    simp only [Bool.and_eq_true, beq_iff_eq] at e
    rw [← e.1]; exact set_mem.1 (VS.sub_sound e.2 (k c hc))
  sel := by native_decide
  full := ⟨_, full_ok⟩
  steps t ht := by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, _, List.mem_singleton.2 rfl, load0_ok⟩
    · exact ⟨_, _, List.mem_map.2 ⟨t, ht, rfl⟩, later_ok⟩

#print axioms passing_loads
end Smb.Level.Play.Bounce
