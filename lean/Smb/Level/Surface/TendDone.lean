import Smb.Level.Surface.TendSet
import Smb.Level.Surface.TendHead8
import Smb.Level.Surface.TendHeadA
import Smb.Level.Surface.TendTail1
import Smb.Level.Surface.TendTail2
import Smb.Level.Surface.TendTail3
import Smb.Level.Surface.TendPole

/-! # `Tended` is carried: the checks put in (`Common.Kept`) -/
namespace Smb.Level.Surface.Tend

theorem checks : Checks where
  heads vs h := by
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact head8
    · exact headA
  tails P h := by
    simp only [phases, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact tail_before
    · exact tail_between
    · exact tail_behind
  grip := pole_ok

/-- **From the exit pipe to the tick in front of a grab**, at any size, hurt or not. -/
theorem tended_kept (P : Paged) : Common.Kept fun _ c => Tended c.p.ram := kept_tended checks P

#print axioms tended_kept
#print axioms stage_of
end Smb.Level.Surface.Tend
