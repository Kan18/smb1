import Smb.Level.Surface.PoleHold
import Smb.Level.Surface.WideWhole

/-!
# How far left the screen can stand at a grab

`Holds.from56`: the pole takes hold of him from pixel `$C56` on (`HandleClimbing` looks at the low digit of his pixel, and the probe must be in the pole's column).
`Holds.rim`: in front of the collision his routine has him less than 240 pixels from the screen's left edge, so the edge is at pixel `$B67` or further.
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Symbolic Smb.Sim.Bgc Smb.Sim.SideClimb Smb.Level.Play Smb.Abs
open Smb.Bound.SpeedLink (HC hc)

private theorem from_column (x dx : UInt8) (x1 : 0x40 ≤ x) (x2 : x < 0x80) (hx : dx ≤ 0x0D) (w : (6 ≤ (x &&& 15) && (x &&& 15) < 10 : Bool) = true)
    (h : (((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) &&& 0x0F) +
      (bif ((((0x0C : UInt8) + (bif dx.toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 ||| ((dx + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0) = 6) : 0x56 ≤ x := by
  bv_decide

/-- His pixel at a grab. -/
theorem Holds.from56 {r : Ram} (h : Holds r) (at_ : Ready r ∨ (Above r ∧ Straight r)) : 0x56 ≤ r 0x86 := by
  have at' : Ready r ∨ Above r := at_.imp id (·.1)
  obtain ⟨_, k, _⟩ := h.probe at'
  have pg : r 0x6D = 0x0C := at'.elim (·.page) (·.page)
  have x1 : 0x40 ≤ r 0x86 := at'.elim (·.x1) (·.x1)
  have x2 : r 0x86 < 0x80 := at'.elim (·.x2) (·.x2)
  obtain ⟨s8, s6⟩ := side_x (on_imp h.1)
  have w := h.2
  unfold window at w
  rw [← s8] at x1 x2 ⊢
  rw [← s6] at pg
  have box : bgcY (bgcPre r) = 0 ∨ bgcY (bgcPre r) = 2 := at'.elim (·.states.1.box) (·.air.2.2.box2)
  have eb : sideInput r 0xEB = bbOffset cart (bgcY (bgcPre r)) := sideRam_EB _ _
  have ad := of_decide_eq_true (List.all_eq_true.1 adders0 _ (box_mem box))
  have dd : bbXAdd cart (sideInput r 0xEB + sideHitProbe cart (sideInput r)) ≤ 0x0D := by
    rw [eb]
    rcases k with e | e <;> rw [e]
    · rw [ad.2.2.2.2.1.1]; decide
    · rw [ad.2.2.2.2.2.2.1]; decide
  have c : bbLo cart (sideInput r) 0 (sideInput r 0xEB + sideHitProbe cart (sideInput r)) = 6 := h.column at_
  have ex : bbXPos (sideInput r) 0 = sideInput r 0x86 := by unfold bbXPos; exact congrArg _ (by decide)
  have ep : bbPage (sideInput r) 0 = sideInput r 0x6D := by unfold bbPage; exact congrArg _ (by decide)
  unfold bbLo bbColumn bbXSum at c
  simp only [ex, ep, pg] at c
  exact from_column _ _ x1 x2 dd w c

/-- **At any grab the screen's left edge is at pixel `$B67` or further.** -/
theorem Holds.rim {r : Ram} (h : Holds r) (at_ : Ready r ∨ (Above r ∧ Straight r)) (shown : 0 ≤ Wide.dist r ∧ Wide.dist r ≤ 239) : 0xB67 ≤ (hc r).L := by
  have x := UInt8.le_iff_toNat_le.1 (h.from56 at_)
  have x2 := UInt8.lt_iff_toNat_lt.1 (at_.elim (·.x2) (·.1.x2))
  have pg : r 0x6D = 0x0C := at_.elim (·.page) (·.1.page)
  have p : Push.px r = 0xC00 + (r 0x86).toNat := by unfold Push.px; rw [pg]; rfl
  simp only [UInt8.reduceToNat] at x x2
  unfold Wide.dist at shown
  refine UInt16.le_iff_toNat_le.2 ?_
  show 0xB67 ≤ _
  omega

#print axioms Holds.rim
end Smb.Level.Surface
