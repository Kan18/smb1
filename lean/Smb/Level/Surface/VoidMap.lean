import Smb.Level.Surface.OpenHills
import Smb.Level.Surface.ArcHills
import Smb.Level.Surface.BriskTick
import Smb.Level.Surface.Laid

/-!
# The premises on the map between the stairs and the pole, from what is carried

`Bare`: the two cells that `Opened` leaves open, `$0500` and `$0570` (rows 0 and 7 of column 192), are empty.

* `hills_of`: `Hills` from `Opened` and `Bare`, at any time.
* `Laid.cleared`: `Cleared` from `Laid` and `Bare`: rows 8 to 10 are empty once the loader has drawn them, and it has where he can touch them.
-/
namespace Smb.Level.Surface.Void
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Bed
open Smb.Level.Surface.Arcs (Hills HillsBy cell)
open Smb.Level.Surface.Steer (Cleared openLeft openRight)
open Smb.Bound.SpeedLink (HC hc)

variable {r : Ram} {c : Plan.Core}

/-- Rows 0 and 7 of column 192, the cells that `Opened` leaves open. -/
def Bare (r : Ram) : Prop := r 0x500 = 0 ∧ r 0x570 = 0

/-- The rows and columns of `Hills`, and row 7 for `Cleared`. -/
theorem places_in : ((List.range 3).all fun q => (List.range 18).all fun c => cell q (179 + c) == Map.place (179 + c) q &&
      ((Open.highPlaces.contains (179 + c, q)) || Map.place (179 + c) q == 0x500)) = true ∧
    ((List.range 8).all fun q => (List.range 8).all fun c => cell q (190 + c) == Map.place (190 + c) q &&
      ((Open.behindPlaces.contains (190 + c, q)) || [0x500, 0x570].contains (Map.place (190 + c) q))) = true ∧
    ((List.range 8).all fun q => cell q 189 == Map.place 189 q && (Open.stairTop ≤ q || Open.highPlaces.contains (189, q))) = true := by native_decide

theorem over_empty (O : Opened r) (B : Bare r) {q k : Nat} (hq : q < 3) (lo : 179 ≤ k) (hi : k ≤ 196) : r (cell q k) = 0 := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 places_in.1 q (List.mem_range.2 hq)) (k - 179) (List.mem_range.2 (by omega))
  rw [show 179 + (k - 179) = k by omega] at t
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem] at t
  rw [t.1]
  rcases t.2 with m | e
  · exact O.high m
  · rw [e]; exact B.1
theorem behind_empty (O : Opened r) (B : Bare r) {q k : Nat} (hq : q < 8) (lo : 190 ≤ k) (hi : k ≤ 197) : r (cell q k) = 0 := by
  have t := List.all_eq_true.1 (List.all_eq_true.1 places_in.2.1 q (List.mem_range.2 hq)) (k - 190) (List.mem_range.2 (by omega))
  rw [show 190 + (k - 190) = k by omega] at t
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at t
  rw [t.1]
  rcases t.2 with m | e | e
  · exact O.behind m
  · rw [e]; exact B.1
  · rw [e]; exact B.2
theorem stairs_last (O : Opened r) {q : Nat} (hq : q < 8) : r (cell q 189) = 0 ∨ r (cell q 189) = 0x61 := by
  have t := List.all_eq_true.1 places_in.2.2 q (List.mem_range.2 hq)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at t
  rw [t.1]
  rcases t.2 with m | m
  · exact O.stairs m (by omega)
  · exact .inl (O.high m)

/-- **`Hills`, from what is carried.** -/
theorem hills_of (O : Opened r) (B : Bare r) : Hills r where
  over _ hq _ c1 c2 _ _ := over_empty O B hq c1 c2
  behind _ hq _ c1 c2 _ _ := behind_empty O B hq c1 (by omega)
  last _ hq _ _ := stairs_last O hq

/-! ## Rows 7 to 10 -/

theorem beside_pole : ((List.range 2).all fun m => [8, 9, 10].all fun q => Map.tile (196 + m) q == 0) = true := by native_decide

theorem cols_in : ∀ k ∈ List.range 196, (decide (k < 190) || decide (k ∈ Open.lastCols)) = true := by native_decide
/-- Rows 8 to 10 of the columns 190 to 197, once they are drawn. -/
theorem Laid.empty (L : Laid c) {k q : Nat} (lo : 190 ≤ k) (hi : k ≤ 197) (hq : q = 8 ∨ q = 9 ∨ q = 10) (s : 16 * k < Scroll.screen c.p.ram + 353) :
    c.p.ram (Map.place k q) = 0 := by
  by_cases b : k < 196
  · refine L.opened.low L.timely.keel ?_ hq s
    have := cols_in k (List.mem_range.2 b)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left (by omega)
  · have t := List.all_eq_true.1 (List.all_eq_true.1 beside_pole (k - 196) (List.mem_range.2 (by omega))) q (by rcases hq with rfl | rfl | rfl <;> decide)
    rw [show 196 + (k - 196) = k by omega] at t
    exact (L.map.celled.cell L.timely.keel (by omega) (by omega) hq s).trans (beq_iff_eq.1 t)

/-- A cell of row 7, or one of rows 8 to 10. -/
def sorted (a0 n : Nat) (l : List UInt16) : Bool := l.all fun a => (List.range n).any fun m => cell 7 (a0 + m) == a || [8, 9, 10].any fun q => Map.place (a0 + m) q == a
theorem left_cells : sorted 190 3 openLeft = true := by native_decide
theorem right_cells : sorted 192 6 openRight = true := by native_decide
theorem sorted_mem {a0 n : Nat} {l : List UInt16} (h : sorted a0 n l = true) {a : UInt16} (ha : a ∈ l) :
    ∃ m < n, cell 7 (a0 + m) = a ∨ ∃ q, (q = 8 ∨ q = 9 ∨ q = 10) ∧ Map.place (a0 + m) q = a := by
  have t := List.all_eq_true.1 h a ha
  simp only [List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at t
  obtain ⟨m, hm, t | ⟨q, hq, t⟩⟩ := t
  · exact ⟨m, hm, .inl t⟩
  · exact ⟨m, hm, .inr ⟨q, by simpa using hq, t⟩⟩

/-- **`Cleared`, from what is carried**, for anyone on the screen. -/
theorem Laid.cleared (L : Laid c) (B : Bare c.p.ram) : Cleared c.p.ram := by
  have scr := L.map.screen
  have w : Scroll.screen c.p.ram < 0xFF00 := by have := L.screen; omega
  have s := (shown_right L.seen (by omega) w).2
  rw [place_split] at s
  have sub := (c.p.ram 0x400).toNat_lt
  constructor
  · intro lo hi a ha
    unfold placeR at lo
    obtain ⟨m, hm, rfl | ⟨q, hq, rfl⟩⟩ := sorted_mem left_cells ha
    · exact behind_empty L.opened B (by omega) (by omega) (by omega)
    · exact Laid.empty L (by omega) (by omega) hq (by omega)
  · intro lo hi a ha
    unfold placeR at lo
    obtain ⟨m, hm, rfl | ⟨q, hq, rfl⟩⟩ := sorted_mem right_cells ha
    · exact behind_empty L.opened B (by omega) (by omega) (by omega)
    · exact Laid.empty L (by omega) (by omega) hq (by omega)

#print axioms hills_of
#print axioms Laid.cleared
end Smb.Level.Surface.Void
