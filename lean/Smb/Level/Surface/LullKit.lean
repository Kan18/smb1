import Smb.Level.Surface.LullLoadSoon
import Smb.Level.Surface.LullLoadLast
import Smb.Level.Surface.MapHints
import Smb.Level.Surface.BedHeights

/-! # `lullWalk`, `lullSoon` and `lullLast`: what they supply to a frame, and the heads -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem soon_loads : lullSoon.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads soon1
  · exact Area.loads soon2
theorem last_loads : lullLast.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads last1
  · exact Area.loads last2

theorem walk_fits : lullWalk.loadFits 11 = true := by native_decide
theorem soon_fits : ([Map.part1, Map.part2].all fun cs => lullSoon.loadFitsAt cs) = true := by native_decide
theorem last_fits : ([tail1, tail2].all fun cs => lullLast.loadFitsAt cs) = true := by native_decide

theorem soon_need (r : Ram) (h : Map.Short r) : ∃ cs, lullSoon.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 soon_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨Map.part1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨Map.part2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [Map.part2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

theorem last_need (r : Ram) (h : Bed.Tail r) : ∃ cs, lullLast.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 last_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨tail1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨tail2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

def walkLull : Lull lullWalk where
  lim := by native_decide
  tock := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  need := fun r => r 0x725 ≤ 11
  fits := fun _ h => ⟨_, walk_fits, pageCells_mem h⟩
  loads := Area.loads walk_loader
  keeps := by native_decide
def soonLull : Lull lullSoon where
  lim := by native_decide
  tock := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  need := Map.Short
  fits := soon_need
  loads := soon_loads
  keeps := by native_decide
def lastLull : Lull lullLast where
  lim := by native_decide
  tock := by native_decide
  hitB := by native_decide
  hitL := by native_decide
  need := Bed.Tail
  fits := last_need
  loads := last_loads
  keeps := by native_decide

theorem walk_spec : lullWalk.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem soon_spec : lullSoon.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem last_spec : lullLast.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem walk_end : lullWalk.listEnd = 0x62 ∧ lullWalk.lastCol = 202 := by native_decide
theorem soon_end : lullSoon.listEnd = 0xFF ∧ lullSoon.lastCol = 224 := by native_decide
theorem last_end : lullLast.listEnd = 0xFF ∧ lullLast.lastCol = 224 := by native_decide

theorem walk_heads : (lulls.all fun e => lullWalk.tripOk (headHints ++ Map.calmHints) (some (0xAEF6, Play.lastLull)) none waiting (cuts2 walkLull.head) [gateBox (stLull e)] []) = true := by
  native_decide
theorem soon_heads : (lulls.all fun e => lullSoon.tripOk (nearHints ++ Map.calmHints) (some (0xAEF6, Play.lastLull)) none waiting (cuts2 soonLull.head) [gateBox (stLull e)] []) = true := by
  native_decide
theorem last_heads : (lulls.all fun e => lullLast.tripOk (nearHints ++ Map.calmHints) (some (0xAEF6, Play.lastLull)) none waiting (cuts2 lastLull.head) [gateBox (stLull e)] []) = true := by
  native_decide

end Smb.Level.Surface.Rest
