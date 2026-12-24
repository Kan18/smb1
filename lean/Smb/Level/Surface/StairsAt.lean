import Smb.Level.Surface.StageAt
import Smb.Level.Surface.StoneSet

/-!
# Behind a grab the stairs are in the buffer

`Path.at_stairs`: `Remains.stairs`, from `Voided` and `Stoned`, which are carried (`Stone.kept_stoned`): with the screen's left edge at `$B6A` or further left the loader has not drawn over the stairs, and it is at most 384 pixels
ahead of the screen (`AtStairs`). The height of the grab does not matter.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)

variable {n q : Nat} {c c' : Plan.Core} {r : Ram}

/-- From call 81 on the loader is at column 206 or further. -/
theorem late_ends : ((List.range 157).all fun i => (decide (i < 81) || decide (206 ≤ Bed.endOf i)) && (decide (81 ≤ i) || decide (Bed.endOf i ≤ 204))) = true := by native_decide
theorem place_of (V : Void.Voided r) (g : Keel 0 r) : ∃ i ≤ 156, Map.Known (Map.own i) r ∧ 16 * Bed.endOf i + (r 0x73D).toNat = Scroll.screen r + 384 := by
  obtain ⟨_, i, hi, k⟩ := V.map
  have l : 0 ≤ i ∧ i ≤ 156 := Bed.Sheet.mem_calls.1 hi
  have a := (Bed.placed_end (List.all_eq_true.1 Stone.void_placed i hi) k).1
  have b := g.gap
  exact ⟨i, l.2, fun d hd => Map.tells_mem (List.all_eq_true.1 (List.all_eq_true.1 Stone.state_own i (List.mem_range.2 (Nat.lt_succ_of_le l.2))) d hd) k, by omega⟩

theorem Path.at_stairs (h : Path n q c) (hq : q < 1416) (V : Void.Voided c.p.ram) (S : Stone.Stoned c.p.ram) (t : Tick oneOne c 1 c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : Steer.AtStairs c'.p.ram := by
  have B := h.busied
  have p := B.placed.2
  have l := B.left
  have edge := h.reach_edge (h.reach (by have := h.few hq; omega) V t on)
  have hi : Stride.pace c.p.ram ≤ 811648 := by omega
  have V' := (B.laid.voided V B.ready hi (.inl ⟨h.play.mode, h.play.freeze, h.play.size⟩) 1 c' t).2
  obtain ⟨S', P⟩ := B.stoned V S t
  have K' := (opened_next (Entry.widen late_last h.roamed.entry) h.laid.opened h.laid.timely.keel ⟨h.fit.upright, h.laid.hale, h.play.mode, h.play.freeze, h.play.size⟩ hi 1 c' t).2.2
  -- the loader does not go back, so the screen's edge is still at 2912 or further
  obtain ⟨i, i1, o, e⟩ := place_of V h.laid.timely.keel
  obtain ⟨j, j1, j2, o'⟩ := P i i1 o
  obtain ⟨k, k1, o2, e'⟩ := place_of V' K'
  have fin : Map.final = 176 := rfl
  have last : Tend.lastCall = 156 := rfl
  obtain rfl : j = k := Map.own_eq (by omega) (by omega) o' o2
  have a := List.all_eq_true.1 late_ends i (List.mem_range.2 (by omega))
  have b := List.all_eq_true.1 late_ends j (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at a b
  have few := keel_few h.laid.timely.keel
  have few' := keel_few K'
  rw [screen_left] at e
  have lo : 2912 ≤ Scroll.screen c'.p.ram + 31 := by
    have : 81 ≤ i := a.2.resolve_right fun k => by omega
    have := b.1.resolve_left (by omega)
    omega
  intro left
  have left := UInt16.le_iff_toNat_le.1 left
  rw [show (0xB6A : UInt16).toNat = 2922 from rfl] at left
  exact ⟨S'.stairs V' K' (by show 2752 ≤ _; omega) (by rw [screen_left]; show _ ≤ 3039; omega), Nat.le_of_eq K'.gap⟩

#print axioms Path.at_stairs
end Smb.Level.Surface.Common
