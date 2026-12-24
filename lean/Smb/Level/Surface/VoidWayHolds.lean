import Smb.Level.Surface.VoidWay
import Smb.Level.Surface.VoidMap
import Smb.Level.Surface.VoidHolds

/-!
# From `Opened` and `Voided` into `soonV` and `lastV`, and from there into `void`

`Voided.bare`: `Voided` has the two empty cells that `VoidMap` asks for. `soonV_mem`, `lastV_mem`: in front of a frame. `soonV_void`, `lastV_void`: at the enemies.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed

variable {r : Ram}

theorem bare_told : (Map.tells sheet.extra (0x500, .set [0]) && Map.tells sheet.extra (0x570, .set [0])) = true := by native_decide
theorem Voided.bare (V : Voided r) : Bare r := by
  have t := bare_told
  rw [Bool.and_eq_true] at t
  exact ⟨by simpa [VS.mem] using Map.tells_mem t.1 V.map.1, by simpa [VS.mem] using Map.tells_mem t.2 V.map.1⟩
theorem emptied_told : (emptied.all fun a => Map.tells sheet.extra (a.toUInt16, .set [0])) = true := by native_decide
theorem Voided.emptied (V : Voided r) : ∀ a ∈ Void.emptied, r a.toUInt16 = 0 := fun a ha => by
  simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 emptied_told a ha) V.map.1

/-! ## The rows of a slot -/

/-- Where the cells are in `g`, each of the rows `R` is impossible or in one of the rows `S`. -/
def narrow (g : UInt16 → VS) (R S : List Cells) : Bool := R.all fun row =>
  (row.any fun d => allBytes.all fun v => !(d.2.mem v && (g d.1).mem v)) || S.any fun row' => row'.all fun d => meets (g d.1) (says row d.1) d.2
theorem narrow_mem {g : UInt16 → VS} {R S : List Cells} (h : narrow g R S = true) (glob : ∀ a, (g a).mem (r a) = true) (k : ∃ row ∈ R, ∀ d ∈ row, d.2.mem (r d.1) = true) :
    ∃ row ∈ S, ∀ d ∈ row, d.2.mem (r d.1) = true := by
  obtain ⟨row, hr, k⟩ := k
  have t := List.all_eq_true.1 h row hr
  rw [Bool.or_eq_true] at t
  rcases t with t | t
  · obtain ⟨d, hd, t⟩ := List.any_eq_true.1 t
    have t := List.all_eq_true.1 t _ (Play.mem_allBytes (r d.1))
    rw [k d hd, glob d.1] at t; cases t
  · obtain ⟨row', hr', t⟩ := List.any_eq_true.1 t
    exact ⟨row', hr', fun d hd => meets_mem (List.all_eq_true.1 t d hd) (glob d.1) (says_mem k d.1)⟩

set_option maxRecDepth 100000 in
theorem sheet_soonD : sheetOk last soonD soonS = true := by native_decide
set_option maxRecDepth 100000 in
theorem sheet_lastD : sheetOk last lastD lastS = true := by native_decide
set_option maxRecDepth 100000 in
theorem slots_soon : slotsOk soonD soonV = true := by native_decide
set_option maxRecDepth 100000 in
theorem slots_last : slotsOk lastD lastV = true := by native_decide
def bothWays (A : Area) (g : UInt16 → VS) : Bool := [8, 9].all fun n => narrow g void.rels[n]!.rows A.rels[n]!.rows && narrow g A.rels[n]!.rows void.rels[n]!.rows
set_option maxRecDepth 100000 in
theorem ways_soon : bothWays soonV (gAt soonD.G) = true := by native_decide
set_option maxRecDepth 100000 in
theorem ways_last : bothWays lastV (gAt lastD.G) = true := by native_decide

theorem to_way {A D : Area} (s : slotsOk D A = true) (w : bothWays A (gAt D.G) = true) (m : D.Mem r) (V : Voided r) : A.Mem r := by
  have w8 := List.all_eq_true.1 w 8 (by decide)
  have w9 := List.all_eq_true.1 w 9 (by decide)
  rw [Bool.and_eq_true] at w8 w9
  exact (slots_mem s).2 ⟨m, narrow_mem w8.1 m.glob V.zero, narrow_mem w9.1 m.glob V.one⟩
theorem from_way {A D : Area} (s : slotsOk D A = true) (w : bothWays A (gAt D.G) = true) (m : A.Mem r) : D.Mem r ∧ Slot 8 r ∧ Slot 9 r := by
  have w8 := List.all_eq_true.1 w 8 (by decide)
  have w9 := List.all_eq_true.1 w 9 (by decide)
  rw [Bool.and_eq_true] at w8 w9
  obtain ⟨d, z, o⟩ := (slots_mem s).1 m
  exact ⟨d, narrow_mem w8.2 d.glob z, narrow_mem w9.2 d.glob o⟩

/-! ## The sheets -/

theorem soon_sheet : ((List.range 85).all (turns (gAt last.G) soonS sheet)) = true := by native_decide
theorem last_sheet : ((List.range 157).all fun i => decide (i < 73) || turns (gAt last.G) lastS sheet i) = true := by native_decide

theorem soonV_mem (m : last.Mem r) (s : Open.soonSheet.Holds r) (V : Voided r) : soonV.Mem r :=
  to_way slots_soon ways_soon ((sheet_mem sheet_soonD).2 ⟨m, without_holds s V.emptied⟩) V
theorem lastV_mem (m : last.Mem r) (s : Open.lastSheet.Holds r) (V : Voided r) : lastV.Mem r :=
  to_way slots_last ways_last ((sheet_mem sheet_lastD).2 ⟨m, without_holds s V.emptied⟩) V

theorem soonV_void (m : soonV.Mem r) : void.Mem r := by
  obtain ⟨d, z, o⟩ := from_way slots_soon ways_soon m
  obtain ⟨l, e, i, hi, k⟩ := (sheet_mem sheet_soonD).1 d
  have hj : 0 ≤ i ∧ i ≤ 84 := Sheet.mem_calls.1 hi
  exact void_mem.2 ⟨l, turned (List.all_eq_true.1 soon_sheet i (List.mem_range.2 (by omega))) l.glob e k, z, o⟩
theorem lastV_void (m : lastV.Mem r) : void.Mem r := by
  obtain ⟨d, z, o⟩ := from_way slots_last ways_last m
  obtain ⟨l, e, i, hi, k⟩ := (sheet_mem sheet_lastD).1 d
  have hj : 73 ≤ i ∧ i ≤ 156 := Sheet.mem_calls.1 hi
  have t := List.all_eq_true.1 last_sheet i (List.mem_range.2 (by omega))
  simp only [show ¬ i < 73 by omega, decide_false, Bool.false_or] at t
  exact void_mem.2 ⟨l, turned t l.glob e k, z, o⟩

#print axioms soonV_void
#print axioms lastV_void
end Smb.Level.Surface.Void
