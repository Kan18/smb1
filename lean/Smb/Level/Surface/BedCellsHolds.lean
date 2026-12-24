import Smb.Level.Surface.BedCellsArea
import Smb.Level.Surface.BedFloor
import Smb.Level.Surface.MapFrame

/-!
# The cells around the pole: `Celled`, which makes `cellWalk`, `cellSoon` and `cellLast` of `dryWalk` and `dryNear`

`Sheet.Holds S r`: the bounds of the sheet hold, and the loader and the cells it draws are in one of its states. `Celled r`: that of `soonSheet` or `lastSheet`.

* `Risen.celled`: it holds when he comes out of the exit pipe.
* `Celled.cell`: a cell of rows 8 to 10 in columns 196 to 200 has its tile, once the column starts less than 353 pixels right of the screen's left edge.
* `Celled.base`: `Base`, all of `poleMap`, with the screen at pixel 2848 or more.
* `Celled.low`: which tiles there can be in rows 8 to 10, everywhere.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Room

namespace Bed
/-- What a list says of the cell `a`. -/
def says (l : Cells) (a : UInt16) : VS := ((l.find? (·.1 == a)).map (·.2)).getD .top

theorem says_mem {l : Cells} {r : Ram} (h : Map.Known l r) (a : UInt16) : (says l a).mem (r a) = true := by
  unfold says
  cases e : l.find? (·.1 == a) with
  | none => rfl
  | some d =>
    have m := List.mem_of_find?_eq_some e
    have k : d.1 = a := by simpa using List.find?_some e
    simpa [k] using h d m

/-- **The sheet is kept.** -/
def Sheet.Holds (S : Sheet) (r : Ram) : Prop := Map.Known S.extra r ∧ ∃ i ∈ S.calls, Map.Known (S.stateOf i) r

theorem Sheet.mem_calls {S : Sheet} {i : Nat} : i ∈ S.calls ↔ S.lo ≤ i ∧ i ≤ S.hi := by
  simp only [Sheet.calls, List.mem_filter, List.mem_range, decide_eq_true_eq]; omega

/-- `B` is `D` with the sheet. -/
def sheetOk (D B : Area) (S : Sheet) : Bool :=
  decide (D.G.size ≤ 0x800) && decide (B.G.size ≤ 0x800) && (D.world == B.world && D.level == B.level) &&
  decide (B.rels.size = D.rels.size + 1) && ((List.range D.rels.size).all fun n => decide (B.rels[n]! = D.rels[n]!)) &&
  (!(B.rels[D.rels.size]!).buf && decide ((B.rels[D.rels.size]!).rows = S.states)) &&
  ((List.range 0x800).all fun i => (gAt B.G i.toUInt16).sub (gAt D.G i.toUInt16) && (gAt B.G i.toUInt16).sub (says S.extra i.toUInt16) &&
    meets (gAt D.G i.toUInt16) (says S.extra i.toUInt16) (gAt B.G i.toUInt16)) &&
  S.extra.all fun d => decide (says S.extra d.1 = d.2 ∧ d.1.toNat < 0x800)

theorem sheet_mem {D B : Area} {S : Sheet} (h : sheetOk D B S = true) {r : Ram} : B.Mem r ↔ D.Mem r ∧ S.Holds r := by
  simp only [sheetOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, hb, h7⟩, h8⟩, h9⟩ := h
  have k (a : UInt16) (l : a.toNat < 0x800) := h8 a.toNat l
  simp only [show ∀ a : UInt16, a.toNat.toUInt16 = a from fun a => UInt16.ofNat_toNat] at k
  constructor
  · refine fun m => ⟨⟨by have := m.base; unfold Area.Base at this ⊢; rwa [h3, h4], fun a => ?_, fun n hn => by rw [← h6 n hn]; exact m.rel n (by omega)⟩, fun d hd => ?_, ?_⟩
    · by_cases l : a.toNat < 0x800
      · exact VS.sub_sound (k a l).1.1 (m.glob a)
      · rw [Due.beyond h1 (Nat.le_of_not_lt l)]; rfl
    · obtain ⟨e, l⟩ := h9 d hd
      have := VS.sub_sound (k d.1 l).1.2 (m.glob d.1)
      rwa [e] at this
    · obtain ⟨⟨l, hl, hm⟩, _⟩ := m.rel D.rels.size (by omega)
      rw [h7] at hl
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hl)
      exact ⟨i, hi, hm⟩
  · refine fun ⟨m, d, i, hi, hm⟩ => ⟨by have := m.base; unfold Area.Base at this ⊢; rwa [← h3, ← h4], fun a => ?_, fun n hn => ?_⟩
    · by_cases l : a.toNat < 0x800
      · exact meets_mem (k a l).2 (m.glob a) (says_mem d a)
      · rw [Due.beyond h2 (Nat.le_of_not_lt l)]; rfl
    · by_cases e : n < D.rels.size
      · rw [h6 n e]; exact m.rel n e
      · obtain rfl : n = D.rels.size := by omega
        exact ⟨⟨_, h7 ▸ List.mem_reverse.2 (List.mem_map.2 ⟨i, hi, rfl⟩), hm⟩, fun b => by rw [hb] at b; cases b⟩

theorem sheet_entry {D B : Area} {S : Sheet} (h : sheetOk D B S = true) {c : Plan.Core} (e : Entry D.Between c) (d : S.Holds c.p.ram) : Entry B.Between c :=
  { e with ram := ⟨(sheet_mem h).2 ⟨e.ram.mem, d⟩, e.ram.two, e.ram.decimal⟩ }

set_option maxRecDepth 100000 in
theorem sheet_walk : sheetOk Due.dryWalk cellWalk walkSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem sheet_soon : sheetOk Due.dryNear cellSoon soonSheet = true := by native_decide
set_option maxRecDepth 100000 in
theorem sheet_last : sheetOk Due.dryNear cellLast lastSheet = true := by native_decide

/-! ## From one sheet to another -/

/-- In state `i`, what `S` says is all that `T` says, given also the bounds `G`. -/
def turns (G : UInt16 → VS) (S T : Sheet) (i : Nat) : Bool :=
  let l := S.stateOf i ++ S.extra
  decide (T.lo ≤ i ∧ i ≤ T.hi) && (T.stateOf i ++ T.extra).all fun d => Map.tells l d || meets (G d.1) (says S.extra d.1) d.2

theorem turned {G : UInt16 → VS} {S T : Sheet} {i : Nat} (h : turns G S T i = true) {r : Ram} (g : ∀ a, (G a).mem (r a) = true)
    (e : Map.Known S.extra r) (s : Map.Known (S.stateOf i) r) : T.Holds r := by
  simp only [turns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  have k (d) (hd : d ∈ T.stateOf i ++ T.extra) : d.2.mem (r d.1) = true :=
    (h.2 d hd).elim (fun t => Map.tells_mem t fun x hx => (List.mem_append.1 hx).elim (s x) (e x)) fun t => meets_mem t (g d.1) (says_mem e d.1)
  exact ⟨fun d hd => k d (List.mem_append_right _ hd), i, Sheet.mem_calls.2 h.1, fun d hd => k d (List.mem_append_left _ hd)⟩

theorem walk_soon : ((List.range 33).all (turns (fun _ => .top) walkSheet soonSheet)) = true := by native_decide
theorem soon_walk : ((List.range 33).all (turns (gAt Due.dryWalk.G) soonSheet walkSheet)) = true := by native_decide
theorem soon_last : ((List.range 85).all fun i => decide (i < 73) || turns (fun _ => .top) soonSheet lastSheet i) = true := by native_decide

theorem risen_sheet : ((soonSheet.stateOf 0 ++ soonSheet.extra).all fun d => (gAt Smb.Bound.Sweep.Rise.arrival.g d.1).sub d.2) = true := by native_decide
end Bed

/-! ## `Celled` -/

/-- **The cells around the pole are there**, as far as the loader has come. -/
def Celled (r : Ram) : Prop := Bed.soonSheet.Holds r ∨ Bed.lastSheet.Holds r

theorem _root_.Smb.Level.Room.Risen.celled {c : Plan.Core} (h : Risen c) : Celled c.p.ram := by
  have k (d) (hd : d ∈ Bed.soonSheet.stateOf 0 ++ Bed.soonSheet.extra) : d.2.mem (c.p.ram d.1) = true :=
    VS.sub_sound (List.all_eq_true.1 Bed.risen_sheet d hd) (h.fits.glob _)
  exact .inl ⟨fun d hd => k d (List.mem_append_right _ hd), 0, Bed.Sheet.mem_calls.2 ⟨Nat.le_refl _, by decide⟩, fun d hd => k d (List.mem_append_left _ hd)⟩

variable {r : Ram}

namespace Bed
/-- The loader's place behind `i` calls: the next column, and with those of the pair in work. -/
def endOf (i : Nat) : Nat := 16 * (Map.value i 0x725).toNat + (Map.value i 0x726).toNat + if (Map.value i 0x71F).toNat = 0 then 0 else if (Map.value i 0x71F).toNat ≤ 4 then 1 else 2
def placed (S : Sheet) (i : Nat) : Bool := ([0x71F, 0x725, 0x726, 0x72C] : List UInt16).all fun a => Map.tells (S.stateOf i) (a, .set [Map.value i a])
theorem soon_placed : (soonSheet.calls.all (placed soonSheet)) = true := by native_decide
theorem last_placed : (lastSheet.calls.all (placed lastSheet)) = true := by native_decide
theorem walk_placed : (walkSheet.calls.all (placed walkSheet)) = true := by native_decide

theorem placed_end {S : Sheet} {i : Nat} (h : placed S i = true) (k : Map.Known (S.stateOf i) r) :
    ahead r = 16 * endOf i + (r 0x73D).toNat ∧ r 0x71F = Map.value i 0x71F ∧ r 0x72C = Map.value i 0x72C := by
  have v (a : UInt16) (ha : a ∈ ([0x71F, 0x725, 0x726, 0x72C] : List UInt16)) : r a = Map.value i a := by
    simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 h a ha) k
  refine ⟨?_, v _ (by decide), v _ (by decide)⟩
  unfold ahead Smb.Sum.column endOf
  rw [rest_eq, v 0x71F (by decide), v 0x725 (by decide), v 0x726 (by decide)]

/-- How far the loader is in state `i`: the bounds that are used. -/
theorem ends : ((List.range 157).all fun i => decide (endOf i ≤ 224) && !(Map.value i 0x72C == 0xFF) && (decide (32 ≤ i) || !(Map.value i 0x72C == 0x62)) &&
    (decide (i < 32) || decide (192 ≤ endOf i)) && (decide (73 ≤ i) || decide (endOf i ≤ 202)) && (decide (i < 73) || decide (204 ≤ endOf i))) = true := by native_decide

theorem end_facts {i : Nat} (h : i ≤ 156) : endOf i ≤ 224 ∧ Map.value i 0x72C ≠ 0xFF ∧ (32 ≤ i ∨ Map.value i 0x72C ≠ 0x62) ∧ (i < 32 ∨ 192 ≤ endOf i) ∧
    (73 ≤ i ∨ endOf i ≤ 202) ∧ (i < 73 ∨ 204 ≤ endOf i) := by
  have := List.all_eq_true.1 ends i (List.mem_range.2 (by omega))
  simpa [and_assoc] using this

/-- **When a cell is drawn**: `late` in the sheet, and the loader's place says that its call was made. -/
def tellsLate (S : Sheet) (l : Late) (col : Nat) : Bool := S.calls.all fun i =>
  Map.tells (S.stateOf i) (l.cell.toUInt16, .set [l.tile.toUInt8]) ||
    decide (16 * endOf i + (if (Map.value i 0x71F).toNat = 0 then 31 else 23 - 3 * (Map.value i 0x71F).toNat) + 1 ≤ 16 * col + 32)

theorem late_cell {S : Sheet} {l : Late} {col : Nat} (t : tellsLate S l col = true) (p : (S.calls.all (placed S)) = true) (h : S.Holds r) (g : Keel 0 r)
    (s : 16 * col < Scroll.screen r + 353) : r l.cell.toUInt16 = l.tile.toUInt8 := by
  obtain ⟨_, i, hi, k⟩ := h
  have t := List.all_eq_true.1 t i hi
  obtain ⟨e, e1, _⟩ := placed_end (List.all_eq_true.1 p i hi) k
  rw [Bool.or_eq_true, decide_eq_true_eq] at t
  refine t.elim (fun t => by simpa [VS.mem] using Map.tells_mem t k) fun t => ?_
  have a := g.gap
  have c := g.count
  rw [← e1] at t
  exfalso
  split at c <;> split at t <;> omega
end Bed

theorem cells_tell : ((List.range 5).all fun m => [8, 9, 10].all fun q =>
    let l : Bed.Late := ⟨(Map.place (196 + m) q).toNat, 0, (Map.tile (196 + m) q).toNat, []⟩
    Bed.tellsLate Bed.soonSheet l (196 + m) && Bed.tellsLate Bed.lastSheet l (196 + m)) = true := by native_decide

/-- **A cell of rows 8 to 10 in columns 196 to 200** is what the level has there, as soon as its column starts less than 353 pixels right of the screen's left edge. -/
theorem Celled.cell (h : Celled r) (g : Keel 0 r) {k q : Nat} (lo : 196 ≤ k) (hi : k ≤ 200) (hq : q = 8 ∨ q = 9 ∨ q = 10) (s : 16 * k < Scroll.screen r + 353) :
    r (Map.place k q) = Map.tile k q := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 cells_tell (k - 196) (List.mem_range.2 (by omega))) q (by rcases hq with rfl | rfl | rfl <;> decide)
  rw [show 196 + (k - 196) = k by omega, Bool.and_eq_true] at t
  have e (a : UInt16) : a.toNat.toUInt16 = a := UInt16.ofNat_toNat
  have e' (a : UInt8) : a.toNat.toUInt8 = a := UInt8.ofNat_toNat
  have x := h.elim (fun h => Bed.late_cell t.1 Bed.soon_placed h g s) fun h => Bed.late_cell t.2 Bed.last_placed h g s
  simpa only [e, e'] using x

theorem extra_floor : ((Bed.early ++ Bed.deep).all fun a => Map.tells Bed.soonSheet.extra (a.toUInt16, .set [0x54]) && Map.tells Bed.lastSheet.extra (a.toUInt16, .set [0x54])) = true := by
  native_decide

/-- Rows 11 and 12 of the columns that are drawn when he comes out of the exit pipe, and of those that take their place. -/
theorem Celled.floors (h : Celled r) {a : Nat} (ha : a ∈ Bed.early ++ Bed.deep) : r a.toUInt16 = 0x54 := by
  have t := List.all_eq_true.1 extra_floor a ha
  rw [Bool.and_eq_true] at t
  rcases h with h | h
  · simpa [VS.mem] using Map.tells_mem t.1 h.1
  · simpa [VS.mem] using Map.tells_mem t.2 h.1

theorem footing_split : ((List.range 0x800).all fun a => !footing a.toUInt16 ||
    (decide (a ∈ Bed.early ++ Bed.deep) && poleMap a.toUInt16 == 0x54) ||
    (List.range 5).any fun m => [8, 9, 10].any fun q => Map.place (196 + m) q == a.toUInt16 && Map.tile (196 + m) q == poleMap a.toUInt16) = true := by native_decide

/-- **The map around the pole is there**, with the screen at pixel 2848 or more. -/
theorem Celled.base (h : Celled r) (g : Keel 0 r) (s : 2848 ≤ Scroll.screen r) : Base r := by
  intro a ha
  have lt : a < 0x800 := by unfold footing at ha; bv_decide
  have t := List.all_eq_true.1 footing_split a.toNat (List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 lt))
  rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at t
  simp only [ha, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, List.mem_range] at t
  rcases t with ⟨m, e⟩ | ⟨m, hm, q, hq, e1, e2⟩
  · have := h.floors m
    rw [show a.toNat.toUInt16 = a from UInt16.ofNat_toNat] at this
    rw [this, e]
  · rw [← e2, ← e1]
    exact h.cell g (by omega) (by omega) (by simpa using hq) (by omega)

/-! ## Every tile of rows 8 to 10 -/

theorem extra_low : (Bed.lowCells.all fun a => Map.tells (Bed.lastSheet.extra) (a.toUInt16, .set ((Bed.withBrick a).map Nat.toUInt8)) &&
    Map.tells (Bed.soonSheet.extra) (a.toUInt16, .set ((Bed.withBrick a).map Nat.toUInt8))) = true := by native_decide

/-- **The tiles of rows 8 to 10**, everywhere and at any time: nothing, a pipe, the stairs' blocks (`$61`), in column 6 of the first half the pole, and at `$05AD` perhaps a brick. -/
theorem Celled.low (h : Celled r) {a : Nat} (ha : a ∈ Bed.lowCells) : r a.toUInt16 ∈ (Bed.withBrick a).map Nat.toUInt8 := by
  have t := List.all_eq_true.1 extra_low a ha
  rw [Bool.and_eq_true] at t
  have := h.elim (fun h => Map.tells_mem t.2 h.1) fun h => Map.tells_mem t.1 h.1
  simpa only [VS.mem, List.contains_iff_mem] using this

/-- As long as the loader is short of pixel 3264 there is no brick either. -/
theorem Celled.plain (h : Celled r) (s : ahead r < 3264) : r 0x5AD ∈ (Bed.poled 0x5AD).map Nat.toUInt8 := by
  rcases h with h | ⟨_, i, hi, k⟩
  · have t : Map.tells Bed.soonSheet.extra (0x5AD, .set ((Bed.poled 0x5AD).map Nat.toUInt8)) = true := by native_decide
    simpa only [VS.mem, List.contains_iff_mem] using Map.tells_mem t h.1
  · have e := (Bed.placed_end (List.all_eq_true.1 Bed.last_placed i hi) k).1
    have b : 73 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
    have := (Bed.end_facts b.2).2.2.2.2.2
    omega

#print axioms Risen.celled
#print axioms Celled.cell
#print axioms Celled.base
#print axioms Celled.low
end Smb.Level.Surface
