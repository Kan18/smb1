import Smb.Level.Surface.SoleRun

/-! # Down on the floor: the run is one of `collides`. The only place that looks at that list; `skip` for a station more, `keep` for one of the three. -/
namespace Smb.Level.Surface.Falling
open Smb.Sum Smb.Abs Smb.Level Smb.Level.Play Smb.Level.Surface

theorem Lands.did {x y : Ram} (h : Lands x y) : Did landFam x y := by
  have e : y 0xCE = x 0xCE &&& 0xF0 := by
    rw [h.height]; have := h.low; have := h.high; generalize x 0xCE = u at *; bv_decide
  have lt : (x 0xCE).toNat < 0xCF := by have := UInt8.lt_iff_toNat_lt.1 h.high; exact Nat.lt_trans this (by decide)
  refine ⟨_, List.mem_singleton.2 rfl, _, List.mem_map.2 ⟨(x 0xCE).toNat, List.mem_range.2 lt, rfl⟩, fun d hd => ?_,
    ⟨_, List.mem_map.2 ⟨8, by simp, rfl⟩, fun d hd => ?_⟩, h.same⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h.engine]
    · simp [VS.mem]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · simp [VS.mem, h.engine']
    · simp [VS.mem, h.stands]
    · simp [VS.mem, h.speed]
    · simp [VS.mem, e]
    · simp [VS.mem, h.frac]

theorem sole_into : Into soleWay (effs2 collides) := by
  repeat first
    | exact .nil
    | refine .keep (fun _ _ h => Lands.did h) ?_
    | refine .keep (fun _ _ (h : Push.Pushed _ _) => h) ?_
    | refine .keep (fun _ _ (h : Did poleFam _ _) => h) ?_
    | refine .skip ?_

theorem sole_collides {r e : Ram} (t : Trip false true flying soleWay r e) : Trip false true flying (effs2 collides) r e := Trip.into sole_into t

#print axioms sole_collides
end Smb.Level.Surface.Falling
