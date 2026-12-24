import Smb.Level.Surface.LullKit
import Smb.Level.Surface.OpenHolds

/-!
# What `Opened` gives of the map, and the sheets of the areas for the frozen frames

* `Opened.celled`, `Opened.bedded`: `Celled` and `Bedded` say nothing that `Opened` does not say.
* `Opened.mapping`: so `Mapping` is `Opened` and `Timely`.
* `Keel.still`: the loader has a turn with the screen at rest, and is in time after it.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

variable {r x y : Ram} {i : Nat}

namespace Rest
open Bed
set_option maxRecDepth 100000 in
theorem lull_walk : sheetOk Due.dryWalk lullWalk bareSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem lull_soon : sheetOk Due.dryNear lullSoon Open.soonSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem lull_last : sheetOk Due.dryNear lullLast Open.lastSheet = true := by native_decide

theorem to_bare : ((List.range 33).all (turns (gAt Due.dryWalk.G) Open.soonSheet bareSheet)) = true := by native_decide
theorem of_bare : ((List.range 33).all (turns (fun _ => .top) bareSheet Open.soonSheet)) = true := by native_decide
theorem soon_cells : ((List.range 85).all (turns (fun _ => .top) Open.soonSheet Bed.soonSheet)) = true := by native_decide
theorem last_cells : ((List.range 157).all fun i => decide (i < 73) || turns (fun _ => .top) Open.lastSheet Bed.lastSheet i) = true := by native_decide

/-- In state `i` the sheet says what `Bedded` says. -/
def beds (S : Sheet) (i : Nat) : Bool :=
  let l := S.stateOf i ++ S.extra
  (Bed.extra.all (Map.tells l)) && (List.range 34).any fun j => (Bed.stateOf j).all (Map.tells l)
theorem soon_beds : (Open.soonSheet.calls.all (beds Open.soonSheet)) = true := by native_decide
theorem last_beds : (Open.lastSheet.calls.all (beds Open.lastSheet)) = true := by native_decide

theorem bedded {S : Sheet} (t : (S.calls.all (beds S)) = true) (h : S.Holds r) : Bedded r := by
  obtain ⟨e, i, hi, k⟩ := h
  have t := List.all_eq_true.1 t i hi
  simp only [beds, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range] at t
  obtain ⟨t1, j, hj, t2⟩ := t
  have kn : Map.Known (S.stateOf i ++ S.extra) r := fun d hd => (List.mem_append.1 hd).elim (k d) (e d)
  exact ⟨fun d hd => Map.tells_mem (t1 d hd) kn, _, List.mem_reverse.2 (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), fun d hd => Map.tells_mem (t2 d hd) kn⟩

/-- Behind the end of the object list the loader is in column 202 or further. -/
theorem overs : ((List.range 157).all fun i => !(Map.value i 0x72C == 0x62) || decide (202 ≤ 16 * (Map.value i 0x725).toNat + (Map.value i 0x726).toNat)) = true := by native_decide

theorem over_of {S : Sheet} (t : (S.calls.all (placed S)) = true) (top : S.hi ≤ 156) (h : S.Holds r) (z : r 0x72C = 0x62) : 202 ≤ column r := by
  obtain ⟨_, i, hi, k⟩ := h
  have t := List.all_eq_true.1 t i hi
  have v (a : UInt16) (ha : a ∈ ([0x71F, 0x725, 0x726, 0x72C] : List UInt16)) : r a = Map.value i a := by
    simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 t a ha) k
  have o := List.all_eq_true.1 overs i (List.mem_range.2 (by have := (Sheet.mem_calls.1 hi).2; omega))
  rw [← v 0x72C (by decide), z] at o
  unfold column
  rw [v 0x725 (by decide), v 0x726 (by decide)]
  simpa using o
end Rest

/-! ## From `Opened` -/

theorem Opened.celled (h : Opened r) : Celled r := by
  rcases h with ⟨e, i, hi, k⟩ | ⟨e, i, hi, k⟩
  · have hj : 0 ≤ i ∧ i ≤ 84 := Bed.Sheet.mem_calls.1 hi
    exact .inl (Bed.turned (List.all_eq_true.1 Rest.soon_cells i (List.mem_range.2 (by omega))) (fun _ => rfl) e k)
  · have hj : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    have t := List.all_eq_true.1 Rest.last_cells i (List.mem_range.2 (by omega))
    simp only [show ¬ i < 73 by omega, decide_false, Bool.false_or] at t
    exact .inr (Bed.turned t (fun _ => rfl) e k)

theorem Opened.bedded (h : Opened r) : Bedded r := h.elim (Rest.bedded Rest.soon_beds) (Rest.bedded Rest.last_beds)

theorem Opened.over (h : Opened r) : r 0x72C = 0x62 → 202 ≤ column r :=
  h.elim (Rest.over_of Open.soon_placed (by decide)) (Rest.over_of Open.last_placed (by decide))

/-- **The map is `Opened`, and the loader in time.** -/
theorem Opened.mapping (h : Opened r) (g : Timely r) : Mapping r := ⟨⟨g, h.bedded⟩, h.celled⟩

/-! ## The loader -/

/-- **The loader's turn with the screen at rest.** -/
theorem Keel.still {fin : UInt8} {col : Nat} (g : Keel 0 x) (h : Loaded fin col x y) (n : x 0x72C ≠ fin) (f : x 0x72C ≠ 0xFF) (o : y 0x72C = 0x62 → 202 ≤ Smb.Sum.column y) :
    Keel 0 y := by
  rcases h with h | ⟨a, b, t, p⟩
  · exact g.congr h
  · obtain ⟨t1, t2, t3, _⟩ := t n
    have g3 : Keel 3 x := ⟨g.gap, g.task, by have := g.count; split at this <;> simp_all <;> omega, g.over⟩
    exact g3.served ⟨a, b, fun _ => ⟨t1, t2, t3, fun _ => Nat.zero_le _⟩, o, f, p⟩

#print axioms Opened.mapping
#print axioms Keel.still
end Smb.Level.Surface
