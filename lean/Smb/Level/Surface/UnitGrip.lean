import Smb.Level.Surface.UnitClose
import Smb.Level.Play.ClockRunFrame

/-!
# The frame of the grab leaves the game timer alone: the cuts

The frames `running` (`$746` = 0, `$0E` not 5) once more, with the cuts of `runJoints`, and `$0E` is known where `RunGameTimer` takes a unit: it is 8 or more there.
Behind that cut `$0E` is followed, so a frame that takes a unit ends with `$0E` at 8 or more. The check is in `UnitGripFrame`.
-/
namespace Smb.Level.Surface.Unit
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface

/-- `RunGameTimer` goes on for these. -/
def counting : List UInt8 := [8, 9, 0xA, 0xC]
def gripWatch : Follow := { running with held := 0x0E :: running.held }

/-- At the head of `RunGameTimer` there is one box for each `$0E`, so that its test tells them apart. -/
def taskAlts : List Cells := ([2, 3, 4, 5, 6, 7, 8, 9, 0xA, 0xB, 0xC] : List UInt8).map fun u => [(0x0E, .set [u])]

theorem task_cover (r : Ram) (m : passing.Mem r) : ∃ l ∈ taskAlts, ∀ d ∈ l, d.2.mem (r d.1) = true := by
  have k : (allBytes.all fun u => !(gAt clock.G 0x0E).mem u || ([2, 3, 4, 5, 6, 7, 8, 9, 0xA, 0xB, 0xC] : List UInt8).contains u) = true := by native_decide
  have h := List.all_eq_true.1 k _ (Play.mem_allBytes (r 0x0E))
  rw [(passing_mem.1 m).glob 0x0E] at h
  refine ⟨_, List.mem_map.2 ⟨r 0x0E, by simpa using h, rfl⟩, fun d hd => ?_⟩
  rw [List.mem_singleton.1 hd]; simp [VS.mem]

/-- The boxes of that test are kept apart by `$0E` up to the cuts. -/
def gripHints : String := clockHints ++ "\nsplitcr e b74f b7a4\n"

def gripJoints : List (Joint passing × Follow) :=
  [(timersJoint passing passing_timers, running), (markJointAt passing passing_limits 0x811B, running),
   ((forkJoint passing passing_limits 0xB74F taskAlts task_cover).rooted 0xF7, running),
   (forkJoint passing passing_limits 0xB764 clockAlts clock_cover, running),
   (forkJoint passing passing_limits 0xB769 digitAlts (fun r m => digit_cover r (passing_mem.1 m)), running), (upJoint.rooted 0xF7, running),
   ((runJoint.rooted 0xF7).knowing (0x0E, .set counting), gripWatch),
   (markJointAt passing passing_limits 0xAF38, gripWatch)]

end Smb.Level.Surface.Unit
