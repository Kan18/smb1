import Smb.Level.Surface.RiseRun

/-! # On his way up near the floor: the run is one of `collides`. The only place that looks at that list; `skip` for a station more, `keep` for one of the four. -/
namespace Smb.Level.Surface.Falling
open Smb.Sum Smb.Abs Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `lowFam` says more than `landFam`: less is asked there, and the same is said behind it. -/
theorem low_land {x y : Ram} (h : Did lowFam x y) : Did landFam x y := by
  obtain ⟨F, hF, q, hq, pre, ⟨l, hl, post⟩, same⟩ := h
  obtain rfl := List.mem_singleton.1 hF
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
  have lt : n < 0xCF := by have := (List.mem_filter.1 hn).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; omega
  exact ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨n, List.mem_range.2 lt, rfl⟩, pre, ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, post⟩, same⟩

theorem rise_into : Into riseWay (effs2 collides) := by
  repeat first
    | exact .nil
    | refine .keep (fun _ _ (h : Did (upFam one9F 1) _ _) => h) ?_
    | refine .keep (fun _ _ h => low_land h) ?_
    | refine .keep (fun _ _ (h : Push.Pushed _ _) => h) ?_
    | refine .keep (fun _ _ (h : Did poleFam _ _) => h) ?_
    | refine .skip ?_

theorem rise_collides {r e : Ram} (t : Trip false true flying riseWay r e) : Trip false true flying (effs2 collides) r e := Trip.into rise_into t

#print axioms rise_collides
end Smb.Level.Surface.Falling
