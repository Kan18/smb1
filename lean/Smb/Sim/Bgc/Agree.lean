import Smb.Sim.Bgc.Call
import Smb.Sim.Stage

/-!
# `PlayerBGCollision`'s covered paths read only model cells

`AgM q q'`: equal on `Mcell`. With `$CE < $CF` (the routine got past `$DC95`) and `PlayerSize ≤ 1`, every
predicate, `footApply` and the side check agree on such RAMs: the probes read inside `$0500–$069F`
(`Rom.lean`'s range lemmas), and every other read is a model cell. This gives `RespM bgcApply`, the path condition
on the model RAM, and the step from the machine RAM with the return address pushed (`pushB`) to the model RAM.
-/
namespace Smb.Sim.Bgc
open Smb.Routine Smb.Model.Play

set_option maxRecDepth 100000

def AgM (x x' : UInt16 → UInt8) : Prop := ∀ i, Mcell i = true → x i = x' i

theorem mCE : Mcell 0xCE = true := by decide
theorem m9F : Mcell 0x9F = true := by decide
theorem m74E : Mcell 0x74E = true := by decide
theorem m784 : Mcell 0x784 = true := by decide
theorem m70E : Mcell 0x70E = true := by decide
theorem m0B : Mcell 0x0B = true := by decide
theorem m86 : Mcell 0x86 = true := by decide
theorem m6D : Mcell 0x6D = true := by decide
theorem m714 : Mcell 0x714 = true := by decide
theorem m754 : Mcell 0x754 = true := by decide
theorem m704 : Mcell 0x704 = true := by decide
theorem m45 : Mcell 0x45 = true := by decide
theorem m57 : Mcell 0x57 = true := by decide
theorem m490 : Mcell 0x490 = true := by decide
theorem m1D : Mcell 0x1D = true := by decide
theorem m33 : Mcell 0x33 = true := by decide
theorem m433 : Mcell 0x433 = true := by decide
theorem m785 : Mcell 0x785 = true := by decide

theorem mcellB {a : UInt16} (h : Mcell a = true := by decide) : Mcell a = true := h

set_option maxRecDepth 200000 in
theorem mcell_bb {i : UInt16} (h1 : 0x500 ≤ i) (h2 : i ≤ 0x69F) : Mcell i = true := by
  simp only [Mcell]; revert h1 h2; bv_decide

section
variable {q q' : UInt16 → UInt8} (hA : AgM q q')
include hA

theorem bbAddr_agree (k : UInt8) : bbAddr cart q 0 k = bbAddr cart q' 0 k := by
  have hx : bbXPos q 0 = bbXPos q' 0 := hA 0x86 m86
  have hy : bbYPos q 0 = bbYPos q' 0 := hA 0xCE mCE
  have hp : bbPage q 0 = bbPage q' 0 := hA 0x6D m6D
  simp only [bbAddr, bbLo, bbRow, bbColumn, bbXSum, hx, hy, hp]

theorem tile_agree (k : UInt8) (hr : 0x500 ≤ bbAddr romB q 0 k &&& 0x7FF ∧ bbAddr romB q 0 k &&& 0x7FF ≤ 0x69F) :
    bbTile cart q 0 k = bbTile cart q' 0 k := by
  simp only [bbTile]
  rw [← bbAddr_agree hA k]
  exact hA _ (mcell_bb hr.1 hr.2)

theorem bgcY_agree : bgcY q = bgcY q' := by
  simp only [bgcY, hA 0x714 m714, hA 0x754 m754, hA 0x704 m704]

theorem headProbed_agree : headProbed cart q = headProbed cart q' := by
  simp only [headProbed, hA 0x754 m754, hA 0x714 m714, hA 0xCE mCE]

variable (hce : q 0xCE < 0xCF) (h754 : q 0x754 ≤ 1)
include hce h754

theorem footL_agree : footTileL cart q (bgcY q) = footTileL cart q' (bgcY q') := by
  rw [← bgcY_agree hA]
  exact tile_agree hA _ (foot_range q (sizeIdx_lt q) hce (Or.inl rfl))

theorem footR_agree : footTileR cart q (bgcY q) = footTileR cart q' (bgcY q') := by
  rw [← bgcY_agree hA]
  exact tile_agree hA _ (foot_range q (sizeIdx_lt q) hce (Or.inr rfl))

theorem headTile_agree (hp : headProbed cart q = true) : headTile cart q (bgcY q) = headTile cart q' (bgcY q') := by
  rw [← bgcY_agree hA]
  exact tile_agree hA _ (head_range q h754 hce hp)

theorem headCoin_agree : headCoin cart q (bgcY q) = headCoin cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem headHit_agree : headHit cart q (bgcY q) = headHit cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem headSpeed_agree : headSpeed cart q (bgcY q) = headSpeed cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem footCoin_agree : footCoin cart q (bgcY q) = footCoin cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem footAxeAt_agree : footAxeAt cart q (bgcY q) = footAxeAt cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem pipeEntryAt_agree : pipeEntryAt cart q (bgcY q) = pipeEntryAt cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem lands_agree : lands cart q (bgcY q) = lands cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem impeded_agree : impeded cart q (bgcY q) = impeded cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem springLand_agree : springLand cart q (bgcY q) = springLand cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]

theorem springHold_agree : springHold cart q (bgcY q) = springHold cart q' (bgcY q') := by
  have eL := footL_agree hA hce h754
  have eR := footR_agree hA hce h754
  have eP := headProbed_agree hA
  have eT := headTile_agree hA hce h754
  have c1 := hA 0xCE mCE
  have c2 := hA 0x9F m9F
  have c3 := hA 0x74E m74E
  have c4 := hA 0x784 m784
  have c5 := hA 0x70E m70E
  have c6 := hA 0x0B m0B
  simp only [headCoin, headHit, headBlocked, headBumps, headSpeed, footCoin, footAxeAt, footSolid, footProbed,
    footTile, lands, impeded, pipeEntryAt, springLand, springHold, footStop]
  try simp only [eL, eR, c1, c2, c3, c4, c5, c6]
  all_goals
    by_cases hp : headProbed cart q = true
    · have e := eT hp
      have hq := hp
      rw [eP] at hp
      simp only [hq, hp, e]
    · have hp' : headProbed cart q' = false := by rw [← eP]; simpa using hp
      simp only [Bool.not_eq_true] at hp
      simp only [hp, hp', Bool.false_and, Bool.and_false]


end

/-! ## (a) The side check (`sideHitProbe`, `sideOf`, `sideBlocks`, the three exclusions); (b) `footApply`, `bgcOk`,
`bgcRaw`, `bgcApply`

All by `rw`: a `simp` or `rfl` that closes a goal by unfolding `cart`/`romB` exhausts the kernel's memory. `$484` is
not a model cell, so it drops out of the agreement (it stays in `bgcW`). -/

theorem probe_cases (prg ram : UInt16 → UInt8) :
    sideHitProbe prg ram = 0 ∨ ((sideHitProbe prg ram = 3 ∨ sideHitProbe prg ram = 5) ∧ 0x20 ≤ ram 0xCE) ∨
      ((sideHitProbe prg ram = 4 ∨ sideHitProbe prg ram = 6) ∧ 8 ≤ ram 0xCE) := by
  unfold sideHitProbe
  generalize upperHit (sideTile prg ram 3) = u3
  generalize upperHit (sideTile prg ram 5) = u5
  generalize (sideTile prg ram 4 != 0) = n4
  generalize (sideTile prg ram 6 != 0) = n6
  generalize ram 0xCE = h
  cases u3 <;> cases u5 <;> cases n4 <;> cases n6 <;> simp only [Bool.cond_true, Bool.cond_false, Bool.and_true,
    Bool.and_false, Bool.true_and, Bool.false_and] <;> bv_decide

theorem h8_of {c : UInt8} (h : 0x20 ≤ c) : 8 ≤ c := by revert h; bv_decide

section side
variable {s s' : UInt16 → UInt8} (hA : AgM s s') (heb : s 0xEB = s' 0xEB) {y : UInt8} (hy : y < 3)
  (hoff : s 0xEB = bbOffset romB y) (hce : s 0xCE < 0xCF)
include hA heb hy hoff hce

/-- A probe that runs reads the same metatile. -/
theorem sideTile_agree (k : UInt8) (hk : (k = 3 ∨ k = 5) ∧ 0x20 ≤ s 0xCE ∨ (k = 4 ∨ k = 6) ∧ 8 ≤ s 0xCE) :
    sideTile cart s k = sideTile cart s' k := by
  have hr := side_range s hy hoff hce hk
  have e := tile_agree hA (s 0xEB + k) hr
  unfold sideTile
  rw [← heb]
  exact e

/-- **(a)** The side check's outcome agrees: the probe, its side, whether it impedes, and the three exclusions. -/
theorem side_agree :
    sideHitProbe cart s = sideHitProbe cart s' ∧ sideOf cart s = sideOf cart s' ∧
    sideBlocks cart s = sideBlocks cart s' ∧ noSideCoin cart s = noSideCoin cart s' ∧
    noSideClimb cart s = noSideClimb cart s' ∧ noSidePipeEntry cart s = noSidePipeEntry cart s' := by
  have cCE := hA 0xCE mCE
  have c1D := hA 0x1D m1D
  have c33 := hA 0x33 m33
  have c70E := hA 0x70E m70E
  have t := sideTile_agree hA heb hy hoff hce
  -- the tiles, by height
  have T3 : 0x20 ≤ s 0xCE → sideTile cart s 3 = sideTile cart s' 3 := fun h => t 3 (Or.inl ⟨Or.inl rfl, h⟩)
  have T5 : 0x20 ≤ s 0xCE → sideTile cart s 5 = sideTile cart s' 5 := fun h => t 5 (Or.inl ⟨Or.inr rfl, h⟩)
  have T4 : 8 ≤ s 0xCE → sideTile cart s 4 = sideTile cart s' 4 := fun h => t 4 (Or.inr ⟨Or.inl rfl, h⟩)
  have T6 : 8 ≤ s 0xCE → sideTile cart s 6 = sideTile cart s' 6 := fun h => t 6 (Or.inr ⟨Or.inr rfl, h⟩)
  have ep : sideHitProbe cart s = sideHitProbe cart s' := by
    dsimp only [sideHitProbe]
    by_cases hh : 0x20 ≤ s 0xCE
    · rw [T3 hh, T4 (h8_of hh), T5 hh, T6 (h8_of hh), cCE]
    · have d : decide (0x20 ≤ s 0xCE) = false := decide_eq_false hh
      have d' : decide (0x20 ≤ s' 0xCE) = false := by rw [← cCE]; exact d
      by_cases h8 : 8 ≤ s 0xCE
      · rw [T4 h8, T6 h8, d, cCE, d']; simp only [Bool.false_and]
      · have e8 : decide (s 0xCE < 8) = true := decide_eq_true (by revert h8; generalize s 0xCE = c; bv_decide)
        have e8' : decide (s' 0xCE < 8) = true := by rw [← cCE]; exact e8
        rw [d, e8, cCE, d', e8']; simp only [Bool.false_and, Bool.true_or, cond_false, Bool.cond_true]
  have eo : sideOf cart s = sideOf cart s' := by unfold sideOf; rw [ep]
  refine ⟨ep, eo, ?_, ?_, ?_, ?_⟩
  · unfold sideBlocks blocksSide springBusy
    rw [ep, c70E]
    rcases probe_cases cart s' with hp | ⟨hp, hh⟩ | ⟨hp, hh⟩
    · rw [hp]; rfl
    · rw [← cCE] at hh
      rcases hp with hp | hp <;> rw [hp]
      · rw [T3 hh]
      · rw [T5 hh]
    · rw [← cCE] at hh
      rcases hp with hp | hp <;> rw [hp]
      · rw [T4 hh]
      · rw [T6 hh]
  · unfold noSideCoin upperProbes lowerProbes
    by_cases hh : 0x20 ≤ s 0xCE
    · rw [T3 hh, T4 (h8_of hh), T5 hh, T6 (h8_of hh), cCE]
    · have d : decide (0x20 ≤ s 0xCE) = false := decide_eq_false hh
      have d' : decide (0x20 ≤ s' 0xCE) = false := by rw [← cCE]; exact d
      by_cases h8 : 8 ≤ s 0xCE
      · rw [T4 h8, T6 h8, d, cCE, d']; simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]
      · have d8 : decide (8 ≤ s 0xCE) = false := decide_eq_false h8
        have d8' : decide (8 ≤ s' 0xCE) = false := by rw [← cCE]; exact d8
        rw [d, d8, cCE, d', d8']; simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]
  · unfold noSideClimb lowerProbes
    by_cases h8 : 8 ≤ s 0xCE
    · rw [T4 h8, T6 h8, cCE]
    · have d8 : decide (8 ≤ s 0xCE) = false := decide_eq_false h8
      have d8' : decide (8 ≤ s' 0xCE) = false := by rw [← cCE]; exact d8
      rw [d8, d8']; simp only [Bool.false_and, Bool.not_false, Bool.true_or]
  · unfold noSidePipeEntry upperProbes lowerProbes pipeEntry
    rw [c1D, c33]
    by_cases hh : 0x20 ≤ s 0xCE
    · rw [T3 hh, T4 (h8_of hh), T5 hh, T6 (h8_of hh), cCE]
    · have d : decide (0x20 ≤ s 0xCE) = false := decide_eq_false hh
      have d' : decide (0x20 ≤ s' 0xCE) = false := by rw [← cCE]; exact d
      by_cases h8 : 8 ≤ s 0xCE
      · rw [T4 h8, T6 h8, d, cCE, d']; simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]
      · have d8 : decide (8 ≤ s 0xCE) = false := decide_eq_false h8
        have d8' : decide (8 ≤ s' 0xCE) = false := by rw [← cCE]; exact d8
        rw [d, d8, cCE, d', d8']; simp only [Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]

end side

/-! ## (b) `footApply`, `bgcOk`, `bgcRaw`, `bgcApply` -/

theorem impedeRam_agree {q q' : UInt16 → UInt8} (hA : AgM q q') (a : UInt8) {i : UInt16} (hi : Mcell i = true) :
    impedeRam a q i = impedeRam a q' i := by
  unfold impedeRam impedeInto
  rw [hA 0x6D m6D, hA 0x86 m86, hA 0x490 m490, hA 0x57 m57, hA i hi]

theorem impedeRam_agreeM {q q' : UInt16 → UInt8} (hA : AgM q q') (a : UInt8) : AgM (impedeRam a q) (impedeRam a q') :=
  fun _ hi => impedeRam_agree hA a hi

theorem eb_eq : ((0xEB : UInt16) == 0xEB) = true := by decide
theorem sideRam_EB (q : Ram) (y : UInt8) : bgcSideRam q y 0xEB = bbOffset cart y := by
  unfold bgcSideRam; rw [eb_eq, Bool.cond_true]
theorem ce_eb : ((0xCE : UInt16) == 0xEB) = false := by decide
theorem sideRam_CE (q : Ram) (y : UInt8) : bgcSideRam q y 0xCE = footApply q y 0xCE := by
  unfold bgcSideRam; rw [ce_eb, Bool.cond_false]
theorem bgcY_lt (q : Ram) : bgcY q < 3 := by
  unfold bgcY
  cases (q 0x714 != 0 || q 0x754 != 0) <;> cases (q 0x704 != 0) <;> decide

section foot
variable {q q' : UInt16 → UInt8} (hA : AgM q q') (hce : q 0xCE < 0xCF) (h754 : q 0x754 ≤ 1)
include hA hce h754

theorem footApply_agree : AgM (footApply q (bgcY q)) (footApply q' (bgcY q')) := by
  intro i hi
  have eL := lands_agree hA hce h754
  have eS := springHold_agree hA hce h754
  have eH := headSpeed_agree hA hce h754
  have eI := impeded_agree hA hce h754
  dsimp only [footApply]
  rw [eL, eS, eH, eI, hA 0x1D m1D, hA 0xCE mCE, hA 0x45 m45, impedeRam_agree hA _ hi, hA i hi]

theorem footApply_ce : footApply q (bgcY q) 0xCE < 0xCF := by
  dsimp only [footApply]
  cases lands cart q (bgcY q)
  · exact hce
  · show q 0xCE &&& 0xF0 < 0xCF
    revert hce; generalize q 0xCE = c; bv_decide

/-- The side check's RAMs agree, with the hypotheses of `side_agree`. -/
theorem sideRam_agree : AgM (bgcSideRam q (bgcY q)) (bgcSideRam q' (bgcY q')) := by
  intro i hi
  have hEB : (i == 0xEB) = false := by
    cases h : (i == 0xEB)
    · rfl
    · rw [beq_iff_eq] at h; subst h; revert hi; decide
  simp only [bgcSideRam, hEB, Bool.cond_false]
  exact footApply_agree hA hce h754 i hi

theorem side_agree_q :
    sideOf cart (bgcSideRam q (bgcY q)) = sideOf cart (bgcSideRam q' (bgcY q')) ∧
    sideBlocks cart (bgcSideRam q (bgcY q)) = sideBlocks cart (bgcSideRam q' (bgcY q')) ∧
    noSideCoin cart (bgcSideRam q (bgcY q)) = noSideCoin cart (bgcSideRam q' (bgcY q')) ∧
    noSideClimb cart (bgcSideRam q (bgcY q)) = noSideClimb cart (bgcSideRam q' (bgcY q')) ∧
    noSidePipeEntry cart (bgcSideRam q (bgcY q)) = noSidePipeEntry cart (bgcSideRam q' (bgcY q')) := by
  have ey := bgcY_agree hA
  have heb : bgcSideRam q (bgcY q) 0xEB = bgcSideRam q' (bgcY q') 0xEB := by
    rw [sideRam_EB, sideRam_EB, ey]
  have hoff : bgcSideRam q (bgcY q) 0xEB = bbOffset romB (bgcY q) := by
    rw [sideRam_EB, romB_cart]
  have hce' : bgcSideRam q (bgcY q) 0xCE < 0xCF := by
    rw [sideRam_CE]; exact footApply_ce hA hce h754
  have hy : bgcY q < 3 := bgcY_lt q
  obtain ⟨-, a1, a2, a3, a4, a5⟩ := side_agree (sideRam_agree hA hce h754) heb hy hoff hce'
  exact ⟨a1, a2, a3, a4, a5⟩

end foot

theorem bgcPre_other (r : Ram) {i : UInt16} (h1 : i ≠ 0x1D) (h2 : i ≠ 0x490) : bgcPre r i = r i := by
  simp [bgcPre, h1, h2]

section raw
variable {r r' : Ram} (hA : AgM r r')
include hA

theorem bgcEnter_agree : bgcEnter r = bgcEnter r' := by
  unfold bgcEnter; rw [hA 0x716 (by decide), hA 0x0E (by decide)]

theorem bgcGo_agree : bgcGo r = bgcGo r' := by
  unfold bgcGo; rw [bgcEnter_agree hA, hA 0xB5 (by decide), hA 0xCE mCE]

theorem bgcPre_agree : AgM (bgcPre r) (bgcPre r') := by
  intro i hi
  unfold bgcPre
  rw [bgcEnter_agree hA, hA 0x704 m704, hA 0x1D m1D, hA 0xB5 (by decide), hA i hi]

variable (h754 : r 0x754 ≤ 1)
include h754

theorem pre754 : bgcPre r 0x754 ≤ 1 := by rw [bgcPre_other r (by decide) (by decide)]; exact h754

theorem preCE (hg : bgcGo r = true) : bgcPre r 0xCE < 0xCF := by
  rw [bgcPre_other r (by decide) (by decide)]
  simp only [bgcGo, Bool.and_eq_true, decide_eq_true_eq] at hg
  exact hg.2

/-- **(b)** The path condition agrees. -/
theorem bgcOk_agree : bgcOk r = bgcOk r' := by
  dsimp only [bgcOk]
  rw [← bgcGo_agree hA]
  cases hg : bgcGo r
  · rw [Bool.not_false, Bool.true_or, Bool.true_or]
  · have qA := bgcPre_agree hA
    have hce := preCE hA h754 hg
    have h7 := pre754 hA h754
    obtain ⟨-, -, a3, a4, a5⟩ := side_agree_q qA hce h7
    rw [headCoin_agree qA hce h7, headHit_agree qA hce h7, footCoin_agree qA hce h7, footAxeAt_agree qA hce h7,
      pipeEntryAt_agree qA hce h7, springLand_agree qA hce h7, impeded_agree qA hce h7, a3, a4, a5]

/-- **(b)** The RAM after the covered paths agrees on `Mcell`. -/
theorem bgcRaw_agree : AgM (bgcRaw r) (bgcRaw r') := by
  intro i hi
  dsimp only [bgcRaw]
  rw [← bgcGo_agree hA]
  have qA := bgcPre_agree hA
  cases hg : bgcGo r
  · exact qA i hi
  · have hce := preCE hA h754 hg
    have h7 := pre754 hA h754
    obtain ⟨a1, a2, -, -, -⟩ := side_agree_q qA hce h7
    have fA := footApply_agree qA hce h7
    rw [impeded_agree qA hce h7, a2, a1]
    simp only [Bool.not_true, Bool.cond_false]
    cases impeded cart (bgcPre r') (bgcY (bgcPre r'))
    · cases sideBlocks cart (bgcSideRam (bgcPre r') (bgcY (bgcPre r')))
      · exact fA i hi
      · exact impedeRam_agree fA _ hi
    · exact fA i hi

theorem bgcApply_agree : AgM (bgcApply r) (bgcApply r') := by
  intro i hi
  unfold bgcApply
  rw [bgcRaw_agree hA h754 i hi, hA i hi]

end raw
end Smb.Sim.Bgc
