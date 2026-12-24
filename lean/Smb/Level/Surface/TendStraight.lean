import Smb.Level.Surface.TendStage

/-!
# Beside the pole's column nothing hangs over its block, from the map

`straight_of_map`: `Straight` (rows 0 to 9 of the columns 196 to 199 but the pole's are empty) from `Opened`, once the screen's left edge is at `straightFrom` or further.
-/
namespace Smb.Level.Surface.Tend
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- Pixel of the screen's left edge: columns 196 to 199 are drawn. -/
def straightFrom : Nat := 2864
def shaftCells : List UInt16 := ((List.range 0x800).map Nat.toUInt16).filter fun a => shaft a && a &&& 0xF != 6
theorem straight_told : ([Open.soonSheet, Open.lastSheet].all fun S => S.calls.all fun i => decide (Bed.endOf i ≤ 200) ||
    shaftCells.all fun a => Map.tells (S.stateOf i ++ S.extra) (a, .set [0])) = true := by native_decide

theorem straight_of_map {r : Ram} (h : Opened r) (g : Keel 0 r) (lo : straightFrom ≤ Scroll.screen r) : Straight r := by
  have go {S : Bed.Sheet} (m : S ∈ [Open.soonSheet, Open.lastSheet]) (p : (S.calls.all (Bed.placed S)) = true) (h : S.Holds r) : Straight r := by
    obtain ⟨e, i, hi, k⟩ := h
    have a := (Bed.placed_end (List.all_eq_true.1 p i hi) k).1
    have b := g.gap
    have f := keel_few g
    have z : straightFrom = 2864 := rfl
    have t := List.all_eq_true.1 (List.all_eq_true.1 straight_told S m) i hi
    rw [Bool.or_eq_true, decide_eq_true_eq] at t
    have t := t.resolve_left (by omega)
    intro a ha n
    have l : a < 0x800 := by revert ha; unfold shaft; bv_decide
    have c : a ∈ shaftCells := List.mem_filter.2 ⟨List.mem_map.2 ⟨a.toNat, List.mem_range.2 (UInt16.lt_iff_toNat_lt.1 l), UInt16.ofNat_toNat⟩, by simp [ha, n]⟩
    simpa [VS.mem] using Map.tells_mem (List.all_eq_true.1 t a c) fun x hx => (List.mem_append.1 hx).elim (k x) (e x)
  exact h.elim (go (by simp) Open.soon_placed) (go (by simp) Open.last_placed)

#print axioms straight_of_map
end Smb.Level.Surface.Tend
