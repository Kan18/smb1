import Smb.Level.Surface.BedCellsArea

/-! # The loader of `cellWalk`, `cellSoon` and `cellLast`: it draws every cell of the sheet when it comes to it -/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

set_option maxRecDepth 100000 in
theorem cellWalk_loader : cellWalk.routineOk (cellLoader walkLoaderHints []) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_loader1 : (entriesFor soonBase [Map.part1]).routineOk (cellLoader Map.mapHints Map.part1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem soon_loader2 : (entriesFor soonBase [Map.part2]).routineOk (cellLoader Map.mapHints Map.part2) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_loader1 : (entriesFor lastBase [tail1]).routineOk (cellLoader Map.mapHints tail1) 0xAF92 0xF9 = true := by native_decide
set_option maxRecDepth 100000 in
theorem last_loader2 : (entriesFor lastBase [tail2]).routineOk (cellLoader Map.mapHints tail2) 0xAF92 0xF9 = true := by native_decide

theorem entries_ext (A : Area) (cs : List Cells) : (entriesFor A cs).ext[0]! =
    { A.ext[0]! with entries := A.ext[0]!.entries.flatMap fun e => cs.map fun c => { e with cells := sorted (e.cells ++ c) } } := by
  simp only [entriesFor, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases A.ext[0]? <;> rfl

/-- **The loader's proof for an area with several cases**, put together from the single ones. -/
theorem entries_loads {A : Area} {cs : List Cells} (h : ∀ c ∈ cs, (entriesFor A [c]).Loads) : (entriesFor A cs).Loads := by
  intro c code off b rel ⟨e, he, hold⟩
  rw [entries_ext] at rel hold ⊢ he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have l := h d hd c code off b
  rw [entries_ext] at l
  exact l rel ⟨_, List.mem_flatMap.2 ⟨x, hx, List.mem_cons_self⟩, hold⟩

theorem cellSoon_loads : cellSoon.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads soon_loader1
  · exact Area.loads soon_loader2
theorem cellLast_loads : cellLast.Loads := entries_loads fun c hc => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact Area.loads last_loader1
  · exact Area.loads last_loader2

/-- The loader's part of `Area.Alt`. -/
theorem Loads.spec {A : Area} (h : A.Loads) (s : A.ext.size = 1) (i : Nat) (hi : i < A.ext.size) : ProcSpec A.spec V A.rels A.G A.Base A.ext[i]! := by
  obtain rfl : i = 0 := by omega
  exact fun c code off b rel hold => (h c code off b rel hold).mono fun _ h => h.1

end Smb.Level.Surface.Bed
