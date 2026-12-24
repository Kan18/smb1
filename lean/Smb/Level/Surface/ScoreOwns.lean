import Smb.Level.Surface.ScoreOwn0
import Smb.Level.Surface.ScoreOwn1A
import Smb.Level.Surface.ScoreOwn1B
import Smb.Level.Surface.ScoreOwn1C
import Smb.Level.Surface.ScoreOwn1D

/-! # The two goombas' own turns, all cases -/
namespace Smb.Level.Surface.Score
open Smb.Abs Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem own1 (o : Goon) (h : o ∈ others) : ∃ s, ownOk s 1 o Goon.all = true := by
  simp only [others, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_, own1_walk⟩
  · exact ⟨_, own1_dead⟩
  · exact ⟨_, own1_off⟩
  · exact ⟨_, own1_flag⟩
end Smb.Level.Surface.Score
