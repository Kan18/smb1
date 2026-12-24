import Smb.Level.Surface.OpenArea
import Smb.Level.Surface.Easy

/-! # `openSoon` and `openLast`: what they supply to a frame -/
namespace Smb.Level.Surface.Open
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

set_option maxRecDepth 100000 in
theorem soon1 : (entriesFor Open.soonBase [Map.part1]).routineOk (poleLoader Map.part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon2 : (entriesFor Open.soonBase [Map.part2]).routineOk (poleLoader Map.part2) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last1 : (entriesFor Open.lastBase [tail1]).routineOk (poleLoader tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last2 : (entriesFor Open.lastBase [tail2]).routineOk (poleLoader tail2) 0xAF92 0xF9 = true := by native_decide

theorem soon_loads : openSoon.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads soon1
  · exact Area.loads soon2
theorem last_loads : openLast.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads last1
  · exact Area.loads last2

theorem soon_fits : ([Map.part1, Map.part2].all fun cs => openSoon.loadFitsAt cs) = true := by native_decide
theorem last_fits : ([tail1, tail2].all fun cs => openLast.loadFitsAt cs) = true := by native_decide

theorem soon_need (r : Ram) (h : Map.Short r) : ∃ cs, openSoon.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 soon_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨Map.part1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨Map.part2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [Map.part2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

theorem last_need (r : Ram) (h : Bed.Tail r) : ∃ cs, openLast.loadFitsAt cs = true ∧ ∀ d ∈ cs, d.2.mem (r d.1) = true := by
  have f := List.all_eq_true.1 last_fits
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨tail1, f _ List.mem_cons_self, fun d hd => ?_⟩
    rw [List.mem_singleton.1 hd]; exact Map.low_mem h
  · refine ⟨tail2, f _ (List.mem_cons_of_mem _ List.mem_cons_self), fun d hd => ?_⟩
    simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [VS.mem, h1]
    · exact Map.low_mem h2

/-- From pixel 2879 on no probe of his reads column 173, which shares its cells with the brick's; up to 3174 none reads column 200. -/
def places : List (UInt8 × UInt8 × UInt8) := [(0xB, 0x3F, 0xDF), (0xB, 0xE0, 0xFF), (0xC, 0, 0x66)]

def soonEasy : Easy openSoon where
  lim := by native_decide
  tock := by native_decide
  move := by native_decide
  need := Map.Short
  fits := soon_need
  loads := soon_loads
  keeps := by native_decide
  spots := Bed.heights
def lastEasy : Easy openLast where
  lim := by native_decide
  tock := by native_decide
  move := by native_decide
  need := Bed.Tail
  fits := last_need
  loads := last_loads
  keeps := by native_decide
  spots := (bandsOf places).flatMap fun l => Bed.heights.map (· ++ l)

/-- The columns with a block that can be hit are kept apart from the others, wherever a tile is looked up, and up to the store of the column. -/
def columnHints : String := "\n" ++ String.join (["e40b e431", "dcc4 dcf6", "df8f dfb8", "bced bd4b"].map fun s => "splitcb 6 " ++ s ++ " 1 6 7 8 c d0\n")
/-- The hints of the first half. -/
def headOf : String := lastHints ++ pole ++ slide ++ bedHints ++ Map.calmHints ++ columnHints
/-- An enemy over a tile `$23` puts 0 there (`$E007`). So the pole's column is kept apart from the reads of that tile to the store. -/
def foeHints : String := "\n" ++ String.join (["e41f e431", "e3a8 e3ac", "dff5 e007", "e1b5 e1c7", "e40b e41e"].map fun s => "splitcb 6 " ++ s ++ " 6 7\n")
def tailOf : String := tailHints ++ slide ++ Map.markHints ++ foeHints

theorem soon_end : openSoon.listEnd = 0xFF ∧ openSoon.lastCol = 224 := by native_decide
theorem last_end : openLast.listEnd = 0xFF ∧ openLast.lastCol = 224 := by native_decide
theorem soon_spec : openSoon.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem last_spec : openLast.spec = oneOne := Area.spec_oneOne (by native_decide) (by native_decide) (by native_decide)
theorem soon_start : openSoon.startOk poisedCells = true := by native_decide
theorem last_start : openLast.startOk poisedCells = true := by native_decide

end Smb.Level.Surface.Open
