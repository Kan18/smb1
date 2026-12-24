import Smb.Sim.Bgc.Agree

/-!
# Nothing stops him between the flagpole and the castle's door

About the closed form `bgcApply` of the collision with the level (`$B15A` to `$B15D`). `Clear`: rows 8 to 10 of the block buffer's columns 199 to 204
are empty. Then his right side finds nothing from pixel `$C6B` to `$CC2` (3179 to 3266) at heights `$A0` to `$B7`, and bit 0 of `$490` stays set,
so `PlayerEndLevel` does not count `$746` up. The one other way to clear the bit is a solid tile under his feet at 5 pixels or more into it (`impeded`).
-/
namespace Smb.Level.Surface
open Smb Smb.Model.Play Smb.Routine Smb.Sim.Bgc
set_option maxRecDepth 12000

/-- The cells of rows 8 to 10 in columns 199 to 204. -/
def gap (a : UInt16) : Bool := a &&& 0xFF00 == 0x500 && 0x80 ≤ a &&& 0xFF && a &&& 0xFF < 0xB0 && 7 ≤ a &&& 0xF && a &&& 0xF ≤ 0xC
def Clear (r : Ram) : Prop := ∀ a, gap a = true → r a = 0

/-- Where he is on this way. -/
structure Between5 (r : Ram) : Prop where
  page : r 0x6D = 0x0C
  x : 0x6B ≤ r 0x86 ∧ r 0x86 ≤ 0xC2
  y : 0xA0 ≤ r 0xCE ∧ r 0xCE ≤ 0xB7

theorem right_adders : ∀ y : UInt8, y < 3 → bbXAdd cart (bbOffset cart y + 5) = 0x0D ∧ bbXAdd cart (bbOffset cart y + 6) = 0x0D ∧
    (bbYAdd cart (bbOffset cart y + 5) = 8 ∨ bbYAdd cart (bbOffset cart y + 5) = 0x18) ∧ bbYAdd cart (bbOffset cart y + 6) = 0x18 := by
  have h : ([0, 1, 2] : List UInt8).all (fun y => bbXAdd cart (bbOffset cart y + 5) == 0x0D && bbXAdd cart (bbOffset cart y + 6) == 0x0D &&
      (bbYAdd cart (bbOffset cart y + 5) == 8 || bbYAdd cart (bbOffset cart y + 5) == 0x18) && bbYAdd cart (bbOffset cart y + 6) == 0x18) = true := by native_decide
  intro y hy
  have m : y ∈ ([0, 1, 2] : List UInt8) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; bv_decide
  have := List.all_eq_true.1 h y m
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem probe_cell (x y d : UInt8) (x1 : 0x6B ≤ x) (x2 : x ≤ 0xC2) (y1 : 0xA0 ≤ y) (y2 : y ≤ 0xB7) (hy : d = 8 ∨ d = 0x18) :
    gap ((((0x05 : UInt16) <<< 8 ||| (((((((0x0C : UInt8) + (bif (0x0D : UInt8).toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4) |||
      ((0x0D + x) >>> 4)) &&& 0x0F) + (bif ((((0x0C : UInt8) + (bif (0x0D : UInt8).toUInt16 + x.toUInt16 > 0xFF then 1 else 0)) &&& 1) <<< 4 |||
      ((0x0D + x) >>> 4)) >>> 4 == 0 then 0x00 else 0xD0)).toUInt16) + (((y + d) &&& 0xF0) - 0x20).toUInt16) &&& 0x7FF) = true := by
  unfold gap; bv_decide

/-- A probe 13 pixels to his right and 8 or 24 down reads an empty tile. -/
theorem probe_clear {s : Ram} (h : Clear s) (b : Between5 s) {k : UInt8} (hx : bbXAdd cart k = 0x0D) (hy : bbYAdd cart k = 8 ∨ bbYAdd cart k = 0x18) :
    bbTile cart s 0 k = 0 := by
  obtain ⟨p, ⟨x1, x2⟩, y1, y2⟩ := b
  have ex : bbXPos s 0 = s 0x86 := by unfold bbXPos; exact congrArg s (by decide)
  have ey : bbYPos s 0 = s 0xCE := by unfold bbYPos; exact congrArg s (by decide)
  have ep : bbPage s 0 = s 0x6D := by unfold bbPage; exact congrArg s (by decide)
  have cell := probe_cell (s 0x86) (s 0xCE) (bbYAdd cart k) x1 x2 y1 y2 hy
  rw [← hx, ← p, ← ex, ← ey, ← ep] at cell
  exact h _ cell

theorem side_free {s : Ram} (h : Clear s) (b : Between5 s) {y : UInt8} (hy : y < 3) (he : s 0xEB = bbOffset cart y) :
    sideTile cart s 5 = 0 ∧ sideTile cart s 6 = 0 := by
  obtain ⟨a1, a2, a3, a4⟩ := right_adders y hy
  unfold sideTile
  rw [he]
  exact ⟨probe_clear h b a1 a3, probe_clear h b a2 (.inr a4)⟩

/-- So if anything stops him it is on his left. -/
theorem side_left {s : Ram} (h : Clear s) (b : Between5 s) {y : UInt8} (hy : y < 3) (he : s 0xEB = bbOffset cart y)
    (hit : sideBlocks cart s = true) : sideOf cart s = 2 := by
  obtain ⟨t5, t6⟩ := side_free h b hy he
  have u : upperHit 0 = false := by decide
  unfold sideOf
  unfold sideBlocks at hit
  simp only [Bool.and_eq_true] at hit
  have hit := hit.1
  revert hit
  unfold sideHitProbe
  simp only [t5, t6, u, Bool.and_false, Bool.cond_false]
  cases decide (0xE4 ≤ s 0xCE) <;> cases (decide (0x20 ≤ s 0xCE) && upperHit (sideTile cart s 3)) <;>
    cases (decide (s 0xCE < 8) || decide (0xD0 ≤ s 0xCE)) <;> cases (sideTile cart s 4 != 0) <;> decide

theorem pre_490 {r : Ram} (go : bgcGo r = true) : bgcPre r 0x490 = 0xFF := by
  unfold bgcGo at go
  simp only [Bool.and_eq_true] at go
  have e : ((0x490 : UInt16) == 0x1D) = false := by decide
  unfold bgcPre
  simp only [go.1.1, go.1.2, e, BEq.rfl, Bool.and_false, Bool.and_true, Bool.cond_false, Bool.cond_true]

theorem ne490 : ((0x490 : UInt16) == 0x1D) = false ∧ ((0x490 : UInt16) == 0xCE) = false ∧ ((0x490 : UInt16) == 0x9F) = false ∧
    ((0x490 : UInt16) == 0x433) = false ∧ ((0x490 : UInt16) == 0x484) = false := by decide

theorem impede_490 (side : UInt8) (f : Ram) : impedeRam side f 0x490 = f 0x490 &&& (bif side == 1 then 0xFE else 0xFD) := by
  unfold impedeRam; simp only [BEq.rfl, Bool.cond_true]

theorem foot_490 (q : Ram) (y : UInt8) (pre : q 0x490 = 0xFF) :
    footApply q y 0x490 = bif impeded cart q y then 0xFF &&& (bif q 0x45 == 1 then 0xFE else 0xFD) else 0xFF := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := ne490
  unfold footApply
  simp only [e1, e2, e3, e4, e5, impede_490, BEq.rfl, pre, Bool.true_or, Bool.true_and, Bool.or_false, Bool.cond_false]

theorem apply_490 {r : Ram} (go : bgcGo r = true) : bgcApply r 0x490 =
    (bif impeded cart (bgcPre r) (bgcY (bgcPre r)) then footApply (bgcPre r) (bgcY (bgcPre r))
     else bif sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r))) then
       impedeRam (sideOf cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r)))) (footApply (bgcPre r) (bgcY (bgcPre r)))
     else footApply (bgcPre r) (bgcY (bgcPre r))) 0x490 := by
  have w : bgcW.contains 0x490 = true := by decide
  unfold bgcApply bgcRaw
  rw [w, go]; rfl

theorem bits : (0xFF : UInt8) &&& 1 = 1 ∧ (0xFF : UInt8) &&& 0xFD &&& 1 = 1 ∧ ((2 : UInt8) == 1) = false := by decide

theorem open_490 (q : Ram) (y : UInt8) (hy : y < 3) (pre : q 0x490 = 0xFF) (h : Clear (bgcSideRam q y)) (b : Between5 (bgcSideRam q y))
    (feet : impeded cart q y = false ∨ q 0x45 ≠ 1) :
    (bif impeded cart q y then footApply q y else bif sideBlocks cart (bgcSideRam q y) then
      impedeRam (sideOf cart (bgcSideRam q y)) (footApply q y) else footApply q y) 0x490 &&& 1 = 1 := by
  have foot := foot_490 q y pre
  obtain ⟨b1, b2, b3⟩ := bits
  cases imp : impeded cart q y
  · rw [imp, Bool.cond_false] at foot
    rw [Bool.cond_false]
    cases hit : sideBlocks cart (bgcSideRam q y)
    · rw [Bool.cond_false, foot, b1]
    · rw [Bool.cond_true, side_left h b hy (sideRam_EB q y) hit, impede_490, foot, b3, Bool.cond_false, b2]
  · rw [imp, Bool.cond_true] at foot
    have ne : (q 0x45 == 1) = false := beq_eq_false_iff_ne.2 (feet.resolve_left (by rw [imp]; exact Bool.noConfusion))
    rw [Bool.cond_true, foot, ne, Bool.cond_false, b2]

/-- **Bit 0 of `$490` stays set.** `r` is the state at `$B15A`; `bgcPre r` is it behind the first lines of the routine, which only touch `$1D` and
`$490`. `feet`: his feet are not deep in a solid tile while `$45` = 1. -/
theorem right_open {r : Ram} (go : bgcGo r = true) (h : Clear (bgcSideRam (bgcPre r) (bgcY (bgcPre r))))
    (b : Between5 (bgcSideRam (bgcPre r) (bgcY (bgcPre r))))
    (feet : impeded cart (bgcPre r) (bgcY (bgcPre r)) = false ∨ bgcPre r 0x45 ≠ 1) : bgcApply r 0x490 &&& 1 = 1 := by
  rw [apply_490 go]
  exact open_490 _ _ (bgcY_lt _) (pre_490 go) h b feet

#print axioms right_open
end Smb.Level.Surface
