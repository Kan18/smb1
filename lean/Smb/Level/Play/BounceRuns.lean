import Smb.Level.Play.BounceRun0A
import Smb.Level.Play.BounceRun0B
import Smb.Level.Play.BounceRun0C
import Smb.Level.Play.BounceRun0D
import Smb.Level.Play.BounceRun1A
import Smb.Level.Play.BounceRun1B
import Smb.Level.Play.BounceRun1C
import Smb.Level.Play.BounceRun1D
import Smb.Level.Play.BounceDue

/-! # The checks of the struck blocks in `passing`, together (see `BounceRun` and `BouncePut`). The area `passing` stands for any that fits `clock`, so nothing here is about one level. -/
namespace Smb.Level.Play.Bounce
open Smb.Level.Play.Idle

theorem passing_bouncy : passing.bouncy = true := by native_decide
theorem idle0 : passing.runOk sizeHints 0 [(coreW 0, idleCase 0)] = true := by native_decide
theorem idle1 : passing.runOk sizeHints 1 [(coreW 1, idleCase 1)] = true := by native_decide
theorem passing_puts : passing.putsOk sizeHints = true := by native_decide

theorem some_mem {a n m : Nat} (h : a ≤ m) (h' : m < a + n) : m ∈ some_ a n := List.mem_map.2 ⟨m - a, List.mem_range.2 (by omega), by omega⟩

theorem passing_runs : passing.RunsBlocks where
  knows := passing_bouncy
  idle := both ⟨_, idle0⟩ ⟨_, idle1⟩
  runs k m hm := by
    have hm : m ≤ 74 := hm
    revert k
    by_cases a : m < 17
    · exact both ⟨_, _, some_mem (Nat.zero_le _) (by omega), runs0A⟩ ⟨_, _, some_mem (Nat.zero_le _) (by omega), runs1A⟩
    by_cases b : m < 38
    · exact both ⟨_, _, some_mem (a := 17) (by omega) (by omega), runs0B⟩ ⟨_, _, some_mem (a := 17) (by omega) (by omega), runs1B⟩
    by_cases c : m < 53
    · exact both ⟨_, _, some_mem (a := 38) (by omega) (by omega), runs0C⟩ ⟨_, _, some_mem (a := 38) (by omega) (by omega), runs1C⟩
    · exact both ⟨_, _, some_mem (a := 53) (by omega) (by omega), runs0D⟩ ⟨_, _, some_mem (a := 53) (by omega) (by omega), runs1D⟩

#print axioms passing_runs
end Smb.Level.Play.Bounce
