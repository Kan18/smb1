import Smb.Level.Surface.OpenHolds
import Smb.Level.Surface.DueDry

/-!
# Nothing between the end of the stairs and the pole, from what is carried

From `Opened`, so for a Mario of any size, with `Map.place c r` for the cell of row `r` in column `c`:

* `Opened.high`: rows 0 to 2 of columns 179 to 197 are empty, at any time, but for row 0 of column 192 (`sharedCells`).
* `Opened.behind`: so are rows 0 to 7 of columns 190 to 197, but for rows 0 and 7 of column 192.
* `Opened.stairs`: rows 3 to 7 of column 189 are empty or the stairs' tile. `Opened.stairs_low`: so are its rows 8 to 10, with the premise of `low`.
* `Opened.low`: rows 8 to 10 of the columns 190 to 195 and 201 to 204 (`Open.lastCols`) are empty, as soon as the column starts less than 353 pixels right of the screen's left edge.
* `Opened.dry`, `Opened.timely`: there is no coin's tile either, so `Timely` is `Opened` with `Keel 0`.

`sharedCells`, `$0500` and `$0570`, are rows 0 and 7 of column 192. `Opened` bounds the place of a block that was hit by its row and its column apart, and column 0 stands for a block that was never hit.
-/
namespace Smb.Level.Surface
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

namespace Open
/-- The columns from the pipe to the pole, and the first of those behind the stairs. -/
def fromPipe : Nat := 179
def behindStairs : Nat := stairEnd + 1
def toPole : Nat := 197
def sharedCells : List (Nat × Nat) := [(192, 0), (192, 7)]

def highPlaces : List (Nat × Nat) := ((List.range (toPole + 1 - fromPipe)).flatMap fun c => (List.range stairTop).map fun r => (fromPipe + c, r)).filter (!sharedCells.contains ·)
def behindPlaces : List (Nat × Nat) := ((List.range (toPole + 1 - behindStairs)).flatMap fun c => (List.range 8).map fun r => (behindStairs + c, r)).filter (!sharedCells.contains ·)
def told (l : List (Nat × Nat)) (v : VS) : Bool := l.all fun p => Map.tells soonSheet.extra (Map.place p.1 p.2, v) && Map.tells lastSheet.extra (Map.place p.1 p.2, v)
theorem high_told : told highPlaces (.set [0]) = true := by native_decide
theorem behind_told : told behindPlaces (.set [0]) = true := by native_decide
theorem stairs_told : told ((List.range 5).map fun r => (stairEnd, stairTop + r)) (.set [0, 0x61]) = true := by native_decide
def lowAt (c r : Nat) : Bed.Late := ⟨(Map.place c r).toNat, 0, tileAt c r, []⟩
theorem low_told : (lastCols.all fun c => [8, 9, 10].all fun r => decide (tileAt c r = 0) && Bed.tellsLate soonSheet (lowAt c r) c && Bed.tellsLate lastSheet (lowAt c r) c) = true := by native_decide
theorem stairs_low_told : ([8, 9, 10].all fun r => decide (tileAt stairEnd r = 0x61) && Bed.tellsLate soonSheet (lowAt stairEnd r) stairEnd &&
    Map.tells lastSheet.extra (Map.place stairEnd r, .set [0, 0x61])) = true := by native_decide
/-- What a list says of `a` leaves no room for a coin's tile. -/
def noCoin (l : Cells) (a : UInt16) : Bool := l.any fun d => d.1 == a && !d.2.mem 0xC2
theorem dry_told : (Due.tileCells.all fun a => noCoin soonSheet.extra a && noCoin lastSheet.extra a) = true := by native_decide
end Open

variable {r : Ram}

theorem Opened.told {l : List (Nat × Nat)} {v : VS} (h : Opened r) (t : Open.told l v = true) {c q : Nat} (m : (c, q) ∈ l) : v.mem (r (Map.place c q)) = true := by
  have t := List.all_eq_true.1 t _ m
  rw [Bool.and_eq_true] at t
  exact h.elim (fun h => Map.tells_mem t.1 h.1) fun h => Map.tells_mem t.2 h.1

theorem Opened.high (h : Opened r) {c q : Nat} (m : (c, q) ∈ Open.highPlaces) : r (Map.place c q) = 0 := by simpa [VS.mem] using h.told Open.high_told m
theorem Opened.behind (h : Opened r) {c q : Nat} (m : (c, q) ∈ Open.behindPlaces) : r (Map.place c q) = 0 := by simpa [VS.mem] using h.told Open.behind_told m
theorem Opened.stairs (h : Opened r) {q : Nat} (lo : Open.stairTop ≤ q) (hi : q ≤ 7) : r (Map.place Open.stairEnd q) = 0 ∨ r (Map.place Open.stairEnd q) = 0x61 := by
  unfold Open.stairTop at lo
  have := h.told Open.stairs_told (c := Open.stairEnd) (q := q) (List.mem_map.2 ⟨q - 3, List.mem_range.2 (by omega), by simp only [Open.stairTop]; congr 1; omega⟩)
  simpa [VS.mem] using this

/-- **Rows 8 to 10**, once the column is drawn. -/
theorem Opened.low (h : Opened r) (g : Keel 0 r) {c q : Nat} (hc : c ∈ Open.lastCols) (hq : q = 8 ∨ q = 9 ∨ q = 10) (s : 16 * c < Scroll.screen r + 353) : r (Map.place c q) = 0 := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 Open.low_told c hc) q (by simpa using hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  have x := h.elim (fun h => Bed.late_cell t.1.2 Open.soon_placed h g s) fun h => Bed.late_cell t.2 Open.last_placed h g s
  simpa [Open.lowAt, t.1.1] using x

theorem Opened.stairs_low (h : Opened r) (g : Keel 0 r) {q : Nat} (hq : q = 8 ∨ q = 9 ∨ q = 10) (s : 16 * Open.stairEnd < Scroll.screen r + 353) :
    r (Map.place Open.stairEnd q) = 0 ∨ r (Map.place Open.stairEnd q) = 0x61 := by
  have t := List.all_eq_true.1 Open.stairs_low_told q (by simpa using hq)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  rcases h with h | h
  · have x := Bed.late_cell t.1.2 Open.soon_placed h g s
    exact .inr (by simpa [Open.lowAt, t.1.1] using x)
  · simpa [VS.mem] using Map.tells_mem t.2 h.1

theorem Open.no_coin {l : Cells} {a : UInt16} (t : Open.noCoin l a = true) (k : Map.Known l r) : r a ≠ 0xC2 := by
  obtain ⟨d, hd, t⟩ := List.any_eq_true.1 t
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at t
  intro e
  have := k d hd
  rw [t.1, e, t.2] at this; cases this

/-- **No coin's tile.** -/
theorem Opened.dry (h : Opened r) : Dry r := fun a ha => by
  have t := List.all_eq_true.1 Open.dry_told a ha
  rw [Bool.and_eq_true] at t
  exact h.elim (fun h => Open.no_coin t.1 h.1) fun h => Open.no_coin t.2 h.1
theorem Opened.timely (h : Opened r) (g : Keel 0 r) : Timely r := ⟨g, h.dry⟩

#print axioms Opened.dry
#print axioms Opened.high
#print axioms Opened.low
#print axioms Opened.stairs_low
end Smb.Level.Surface
