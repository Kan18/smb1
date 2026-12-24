import Smb.Level.Surface.HangTick
import Smb.Level.Surface.WideOthers

/-!
# What the tick of a grab costs

`Hung.held`: behind the tick of a grab on the pole's left side (`hang_tick`) the kind of grab is known, for a Mario of any size, by the screen's left edge: from `$B7C` to `$C49`, or from `$B6B` to
`$B7B`, where it holds him at the pole (`Edges`). `Hung.held_any`: also from `$B67` to `$B6A`, for a low grab, where the screen puts him into the stairs (`AtStairs` is asked for there).
It is never further left (`Cling.rim`).
-/
namespace Smb.Level.Surface.Steer
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface
open Smb.Bound.SpeedLink (HC hc)
open Smb.Bound.Sweep (Aligned)
open Smb.Level.Surface.Home (Hold HoldW Kind LowNear stairsMap)
open Smb.Level.Surface.Map (Known)

variable {r : Ram} {c' : Plan.Core} {q : Nat}

/-- The screen's left edges for which the way behind a grab is known. -/
def Edges (r : Ram) : Prop := 0xB6B ≤ (hc r).L ∧ (hc r).L ≤ 0xC49

/-- He comes off the pole, or he is held there. -/
theorem Edges.two (h : Edges r) : (0xB7C ≤ (hc r).L ∧ (hc r).L ≤ 0xC49) ∨ (0xB6B ≤ (hc r).L ∧ (hc r).L ≤ 0xB7B) := by
  unfold Edges at h; revert h; generalize (hc r).L = u; intro h; bv_decide

/-- **A low grab in front of the usual screens.** -/
theorem Hung.seen (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (low : 0xA2 ≤ c'.p.ram 0xCE) (s : 0xB7C ≤ (hc c'.p.ram).L ∧ (hc c'.p.ram).L ≤ 0xC49) : LowNear c' := ⟨h.low_any left entry al up un low, h.own.right, s⟩

/-- **A high one costs 151 moves.** -/
theorem Hung.high_held (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (high : c'.p.ram 0xCE < 0xA2) (s : Edges c'.p.ram) : Hold 151 q c' := by
  rcases s.two with s | s
  · exact (Kind.highSeen ⟨_, h.high_any left entry al up un high s⟩).hold
  · exact (Kind.highStuck ⟨_, h.high_any left entry al up un high s⟩).hold

/-- **Any grab costs 124 moves.** -/
theorem Hung.held (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (s : Edges c'.p.ram) : Hold 124 q c' := by
  rcases u8_split (c'.p.ram 0xCE) 0xA2 with l | l
  · exact (h.high_held (q := q) left entry al up un l s).mono (by decide)
  · rcases s.two with s | s
    · exact (Kind.seen (h.seen left entry al up un l s)).hold
    · exact (Kind.stuck ⟨h.low_any left entry al up un l, h.own.right, s⟩).hold

/-- **A high one with the screen's left edge at `$B6A` or further left costs 61 moves.** -/
theorem Hung.high_back (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (high : c'.p.ram 0xCE < 0xA2) (s : (hc c'.p.ram).L ≤ 0xB6A) : Hold 61 q c' :=
  (Kind.highBackEdge ⟨_, h.high_any left entry al up un high ⟨h.own.rim, s⟩⟩).hold

/-- **With the edge from `$B68` to `$B6A` it costs 85.** -/
theorem Hung.high_far (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (high : c'.p.ram 0xCE < 0xA2) (lo : 0xB68 ≤ (hc c'.p.ram).L) (hi : (hc c'.p.ram).L ≤ 0xB6A) : Hold 85 q c' :=
  (Kind.highBack ⟨_, h.high_any left entry al up un high ⟨lo, hi⟩⟩).hold

/-- What is asked for with the screen's left edge at `$B6A` or further left: the stairs are in the buffer, and the loader has not drawn over them. -/
def AtStairs (r : Ram) : Prop := (hc r).L ≤ 0xB6A → Known stairsMap r ∧ Lead 384 r

theorem AtStairs.of_edge (h : 0xB6B ≤ (hc r).L) : AtStairs r := fun k => by
  exfalso; revert h k; generalize (hc r).L = u; intro h k; bv_decide

/-- **A low grab costs 124 moves**, wherever the screen stands. -/
theorem Hung.low_held (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (low : 0xA2 ≤ c'.p.ram 0xCE) (to_ : (hc c'.p.ram).L ≤ 0xC49) (b : AtStairs c'.p.ram) : Hold 124 q c' := by
  have rim := h.own.rim
  have two : 0xB6B ≤ (hc c'.p.ram).L ∨ (hc c'.p.ram).L ≤ 0xB6A := by generalize (hc c'.p.ram).L = u; bv_decide
  rcases two with s | s
  · exact h.held left entry al up un ⟨s, to_⟩
  · exact (Kind.back ⟨h.low_any left entry al up un low, h.own.right, ⟨rim, s⟩, (b s).1, (b s).2⟩).hold

/-- **Any grab costs 124 moves**, a high one if the screen's left edge is at `$B6B` or further. -/
theorem Hung.held_any (h : Hung r c'.p.ram) (left : c'.p.ram 0x33 = 1) (entry : Entry last.Between c') (al : Aligned c') (up : c'.p.ram 0x759 = 0) (un : Untouched c'.p.ram)
    (to_ : (hc c'.p.ram).L ≤ 0xC49) (b : AtStairs c'.p.ram) (high : c'.p.ram 0xCE < 0xA2 → 0xB6B ≤ (hc c'.p.ram).L) : Hold 124 q c' := by
  rcases u8_split (c'.p.ram 0xCE) 0xA2 with l | l
  · exact h.held left entry al up un ⟨high l, to_⟩
  · exact h.low_held left entry al up un l to_ b

#print axioms Hung.held
#print axioms Hung.held_any
#print axioms Hung.high_far
end Smb.Level.Surface.Steer
