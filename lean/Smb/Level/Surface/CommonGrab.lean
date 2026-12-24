import Smb.Level.Surface.CommonPath
import Smb.Level.Surface.EdgeHang
import Smb.Level.Surface.EdgeSide
import Smb.Level.Surface.HangCost
import Smb.Level.Surface.Everyone

/-!
# The grab, from the common class

`Path.hangs`: whoever takes the pole from `Path`, with the stage set (`Steer.Stage`), hangs on its left side, and the screen stands where it stood or up to 3 pixels further.
`Grabs.costs`: that costs 124 moves of `$77F`, if the screen stands at pixel `$B6B` or further (`Edges`); `Grabs.costs_any`: from `$B67` on for a low grab, with `AtStairs` at `$B6A` or further left, and
no grab is further left (`Grabs.rim`). `Grabs.high`, `Grabs.low`: what `Takes` asks, behind pixel 2944.
-/
namespace Smb.Level.Surface.Common
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Room
open Smb.Bound.SpeedLink (HC hc)
open Smb.Level.Surface.Steer (Hung Edges AtStairs)
open Smb.Level.Surface.Wide (Clocks)
open Smb.Level.Surface.Home (Hold HoldW LowSeen)

variable {Set : Plan.Core → Prop} {n q L U a : Nat} {c c' : Plan.Core}

/-- Behind the tick of a grab from `Path`. -/
structure Grabs (c c' : Plan.Core) : Prop where
  hung : Hung c.p.ram c'.p.ram
  left : c'.p.ram 0x33 = 1
  from_ : (hc c.p.ram).L.toNat ≤ (hc c'.p.ram).L.toNat
  upTo : (hc c'.p.ram).L.toNat ≤ 3089

theorem Path.hangs (G : Given q Set) (s : Set c) (h : Path n q c) (hn : n ≤ 401) (S : Steer.Stage c.p.ram) {k : Nat} (t : Tick oneOne c k c') (on : c'.p.ram 0x0E = 4 ∨ c'.p.ram 0x0E = 5) : Grabs c c' := by
  have lo : 770432 ≤ placeR c.p.ram := Int.not_lt.1 fun lo => by
    have e := ((h.toFree.far (by omega) lo).2 k c' t).2
    cases e with
    | free e => obtain ⟨_, _, F⟩ := e; rcases on with o | o <;> rw [F.play.mode] at o <;> exact absurd o (by decide)
    | hurt _ o => unfold Hits.Out at o; rcases on with e | e <;> rw [e] at o <;> exact absurd o (by decide)
    | leaves d => rcases on with e | e <;> rw [e] at d <;> exact absurd d (by decide)
  have f := h.fitE (G.charts s h).ground
  have play : c.p.ram 0x0E = 8 ∧ c.p.ram 0x747 = 0 ∧ c.p.ram 0x70B = 0 := ⟨h.play.mode, h.play.freeze, h.play.size⟩
  have w := h.wide.high
  have H := Steer.edge_hang_tick hn h.roamed.entry play h.quiet f h.rove h.roamed.herd lo h.way.left S h.untouched t on
  have side := Steer.edge_side_tick hn h.roamed.entry play h.quiet f h.roamed.herd lo h.way.left (by unfold Wide.Rear; omega) t on
  obtain ⟨u, hu, e⟩ := H.own.left
  exact ⟨H, side, by omega, by omega⟩

theorem Grabs.edges (h : Grabs c c') (lo : 0xB6B ≤ (hc c.p.ram).L.toNat) : Edges c'.p.ram :=
  ⟨UInt16.le_iff_toNat_le.2 (Nat.le_trans lo h.from_), UInt16.le_iff_toNat_le.2 (Nat.le_trans h.upTo (by decide))⟩

/-- **Any grab costs 124 moves.** -/
theorem Grabs.costs (h : Grabs c c') (K : Clocks a L U (q + 1) c') (hq : 20 ≤ q) (small : c'.p.ram 0x77F ≤ 0x14) (lo : 0xB6B ≤ (hc c.p.ram).L.toNat) : HoldW 124 (q + 1) c' :=
  ⟨h.hung.held h.left K.entry K.aligned K.up K.untouched (h.edges lo), by omega, small⟩

/-- **The screen's left edge is at pixel `$B67` or further** behind any grab. -/
theorem Grabs.rim (h : Grabs c c') : 0xB67 ≤ (hc c'.p.ram).L.toNat := UInt16.le_iff_toNat_le.1 h.hung.own.rim

/-- **Any grab costs 124 moves**, wherever the screen stands at a low one. -/
theorem Grabs.costs_any (h : Grabs c c') (K : Clocks a L U (q + 1) c') (hq : 20 ≤ q) (small : c'.p.ram 0x77F ≤ 0x14) (b : AtStairs c'.p.ram)
    (high : c'.p.ram 0xCE < 0xA2 → 0xB6B ≤ (hc c.p.ram).L.toNat) : HoldW 124 (q + 1) c' :=
  ⟨h.hung.held_any h.left K.entry K.aligned K.up K.untouched (UInt16.le_iff_toNat_le.2 (Nat.le_trans h.upTo (by decide))) b fun y => (h.edges (high y)).1, by omega, small⟩

/-- **A high one costs 151.** -/
theorem Grabs.high (h : Grabs c c') (K : Clocks a L U (q + 1) c') (lo : 0xB6B ≤ (hc c.p.ram).L.toNat) (y : c'.p.ram 0xCE < 0xA2) : Hold 133 (q + 1) c' :=
  (h.hung.high_held (q := q + 1) h.left K.entry K.aligned K.up K.untouched y (h.edges lo)).mono (by decide)

/-- **A low one behind pixel 2944.** -/
theorem Grabs.low (h : Grabs c c') (K : Clocks a L U (q + 1) c') (lo : 2944 ≤ (hc c.p.ram).L.toNat) (y : 0xA2 ≤ c'.p.ram 0xCE) : LowSeen c' :=
  ⟨h.hung.low_any h.left K.entry K.aligned K.up K.untouched y, h.hung.own.right, UInt16.le_iff_toNat_le.2 (Nat.le_trans lo h.from_), UInt16.le_iff_toNat_le.2 (Nat.le_trans h.upTo (by decide))⟩

#print axioms Path.hangs
#print axioms Grabs.costs_any
end Smb.Level.Surface.Common
