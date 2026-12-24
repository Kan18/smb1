import Smb.Sim.Bgc.Agree
import Smb.Sim.Bgc.Call
import Smb.Slice.Frame41

/-!
# Bgc step (c): `jsr PlayerBGCollision` at `$B15A` to the `rts` at `$B15D` (`Plain`), for `bgcOk`

`bgc_plain`: from `$B15A` with `S = $F7`, ROM the cartridge (`Code Slice.rom`), `bgcOk r` and `PlayerSize ≤ 1`, the
run to `$B15D` (fuel 1210) ends at `$B15D`, `S = $F7`, `bad` unchanged, with the RAM equal to `bgcApply r` outside
`bgcOut` (`$00–$07`, `$1E0–$1F7`, `$EB`, `$FE`, `$FF`). Three paths, each `jsr_call`, a `PlayerBG` call theorem,
an `rts_*`:

* `!bgcGo`: `bgPre_exit_call`, `rts_pre`; the RAM is `bgcPre` (`bgPre_ram_eq`).
* `bgcGo`, `impeded`: `bgImpede_call`, `rts_imp`; the RAM is `footApply` (`foot_eq`, from `Foot.lean`'s cells and
  `footCheck_ram_frame`).
* `bgcGo`, not `impeded`: `bgSide_call`, `rts_side1`/`rts_side2`; the side check reads what `bgcSideRam` holds on
  `Mcell` and `$EB` (`side_facts`, by `side_agree`), so `sideBlocks`/`sideOf` are the model's (`side_ram_eq`).

The machine runs on `pushB r` (the return address at `$1F6/$1F7`); `bgcApply_pushB` moves the result back to `r`
(`bgcApply_agree` on `Mcell`, `bgcRaw_484` for `$484`). The ROM reads go from `prg` to `cart` by `PrgEq`
(`prgEq_of_code`, the `*_prg` lemmas).
-/

namespace Smb.Sim.Bgc
open Smb Smb.Routine Smb.Model.Play Smb.Abs Smb.Symbolic

set_option maxRecDepth 100000

/-- The cells the call leaves as scratch: `$00–$07`, the stack page `$1E0–$1F7`, `$EB`, `$FE`, `$FF`. -/
def bgcOut (i : UInt16) : Bool :=
  i ≤ 7 || (0x1E0 ≤ i && i ≤ 0x1F7) || i == 0xEB || i == 0xFE || i == 0xFF

theorem mcell_out {i : UInt16} (h : Mcell i = true) : bgcOut i = false := by
  revert h; simp only [Mcell, bgcOut]; bv_decide

theorem pushB_other (ram : UInt16 → UInt8) {i : UInt16} (h : bgcOut i = false) : pushB ram i = ram i := by
  have h7 : (i == 0x1F7) = false := by revert h; simp only [bgcOut]; bv_decide
  have h6 : (i == 0x1F6) = false := by revert h; simp only [bgcOut]; bv_decide
  simp only [pushB, h6, h7, Bool.cond_false]

theorem pushB_agree (ram : UInt16 → UInt8) : AgM (pushB ram) ram := fun _ hi => pushB_other ram (mcell_out hi)

theorem impedeRam_other (a : UInt8) (ram : UInt16 → UInt8) {i : UInt16}
    (h : (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D || i == 0) = false) :
    impedeRam a ram i = ram i := by
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [impedeRam, h1, h2, h3, h4, h5, h6, Bool.cond_false]
  cases impedeInto a ram <;> rfl

local macro "wfact" : tactic =>
  `(tactic| (simp only [bgcW, List.contains_cons, List.contains_nil, Bool.or_false]; bv_decide))

theorem footApply_other (q : Ram) (y : UInt8) {i : UInt16} (hw : bgcW.contains i = false) : footApply q y i = q i := by
  have h1 : (i == 29) = false := by revert hw; wfact
  have h2 : (i == 206) = false := by revert hw; wfact
  have h3 : (i == 159) = false := by revert hw; wfact
  have h4 : (i == 1075 || i == 1156) = false := by revert hw; wfact
  have h5 : (i == 1168 || i == 87 || i == 1925 || i == 134 || i == 109) = false := by revert hw; wfact
  simp only [footApply, h1, h2, h3, h4, h5, Bool.cond_false, Bool.false_and]

theorem w_out {i : UInt16} (hw : bgcW.contains i = false) (hi : bgcOut i = false) :
    (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D || i == 0) = false := by
  revert hw hi
  simp only [bgcW, bgcOut, List.contains_cons, List.contains_nil, Bool.or_false]
  bv_decide

/-- The covered paths write only `bgcW` (and `$00`). -/
theorem bgcRaw_keep (r : Ram) {i : UInt16} (hw : bgcW.contains i = false) (hi : bgcOut i = false) :
    bgcRaw r i = r i := by
  have h1 : i ≠ 0x1D := by
    intro e; subst e; revert hw; decide
  have h2 : i ≠ 0x490 := by
    intro e; subst e; revert hw; decide
  dsimp only [bgcRaw]
  cases bgcGo r
  · exact bgcPre_other r h1 h2
  · simp only [Bool.not_true, Bool.cond_false]
    cases impeded cart (bgcPre r) (bgcY (bgcPre r))
    · cases sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r)))
      · simp only [Bool.cond_false]; rw [footApply_other _ _ hw, bgcPre_other r h1 h2]
      · simp only [Bool.cond_true, Bool.cond_false]
        rw [impedeRam_other _ _ (w_out hw hi), footApply_other _ _ hw, bgcPre_other r h1 h2]
    · simp only [Bool.cond_true]; rw [footApply_other _ _ hw, bgcPre_other r h1 h2]

theorem bgcApply_raw (r : Ram) {i : UInt16} (hi : bgcOut i = false) : bgcApply r i = bgcRaw r i := by
  unfold bgcApply
  cases hw : bgcW.contains i
  · rw [Bool.cond_false, bgcRaw_keep r hw hi]
  · rw [Bool.cond_true]

theorem footApply_484 (q : Ram) (y : UInt8) :
    footApply q y 0x484 = bif lands cart q y then 0 else q 0x484 := by
  simp only [footApply, show ((0x484 : UInt16) == 29) = false by decide, show ((0x484 : UInt16) == 206) = false by decide,
    show ((0x484 : UInt16) == 159) = false by decide, show ((0x484 : UInt16) == 1075) = false by decide,
    show ((0x484 : UInt16) == 1156) = true by decide, Bool.cond_false, Bool.cond_true, Bool.false_or]

theorem bgcRaw_484 (r : Ram) :
    bgcRaw r 0x484 = bif bgcGo r && lands cart (bgcPre r) (bgcY (bgcPre r)) then 0 else r 0x484 := by
  have hp : bgcPre r 0x484 = r 0x484 := bgcPre_other r (by decide) (by decide)
  have hk : (0x484 == 0x490 || 0x484 == 0x57 || 0x484 == 0x785 || 0x484 == 0x86 || 0x484 == 0x6D ||
      (0x484 : UInt16) == 0) = false := by decide
  dsimp only [bgcRaw]
  cases bgcGo r
  · rw [Bool.false_and, Bool.cond_false, Bool.not_false, Bool.cond_true, hp]
  · rw [Bool.true_and, Bool.not_true, Bool.cond_false]
    cases impeded cart (bgcPre r) (bgcY (bgcPre r))
    · cases sideBlocks cart (bgcSideRam (bgcPre r) (bgcY (bgcPre r)))
      · rw [Bool.cond_false, Bool.cond_false, footApply_484, hp]
      · rw [Bool.cond_false, Bool.cond_true, impedeRam_other _ _ hk, footApply_484, hp]
    · rw [Bool.cond_true, footApply_484, hp]

theorem w_484 {i : UInt16} (hw : bgcW.contains i = true) (hm : Mcell i = false) : i = 0x484 := by
  revert hw hm
  simp only [bgcW, Mcell, List.contains_cons, List.contains_nil, Bool.or_false]
  bv_decide

/-- The pushed return address changes nothing of the model's result outside `bgcOut`. -/
theorem bgcApply_pushB (ram : Ram) (h754 : ram 0x754 ≤ 1) {i : UInt16} (hi : bgcOut i = false) :
    bgcApply (pushB ram) i = bgcApply ram i := by
  have hA := pushB_agree ram
  have h7 : pushB ram 0x754 ≤ 1 := by rw [pushB_other ram (by decide)]; exact h754
  cases hm : Mcell i
  · unfold bgcApply
    cases hw : bgcW.contains i
    · rw [Bool.cond_false, Bool.cond_false, pushB_other ram hi]
    · rw [Bool.cond_true, Bool.cond_true, w_484 hw hm, bgcRaw_484, bgcRaw_484, ← bgcGo_agree hA,
        pushB_other ram (by decide)]
      cases hg : bgcGo (pushB ram)
      · simp only [Bool.false_and, Bool.cond_false]
      · rw [Bool.true_and, Bool.true_and,
          lands_agree (bgcPre_agree hA) (preCE hA h7 hg) (pre754 hA h7)]
  · exact bgcApply_agree hA h7 i hm


section foot
variable {prg : UInt16 → UInt8} (hP : PrgEq prg romB)
  (htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6)
  (httbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
  {q : Ram} {y : UInt8}
  (hhc : headCoin cart q y = false) (hhh : headHit cart q y = false)
  (hfc : footCoin cart q y = false) (hfa : footAxeAt cart q y = false)
  (hpe : pipeEntryAt cart q y = false) (hsl : springLand cart q y = false)
include hP htbl httbl hhc hhh hfc hfa hpe hsl

/-- The foot check's RAM is `footApply` outside `bgcOut` (stack at `$F5`). -/
theorem foot_eq {i : UInt16} (hi : bgcOut i = false) : footCheck_ram y 0xF5 q prg i = footApply q y i := by
  have hhc' : headCoin prg q y = false := by rw [headCoin_prg hP q y, romB_cart]; exact hhc
  have hhh' : headHit prg q y = false := by rw [headHit_prg hP q y, romB_cart]; exact hhh
  have hfc' : footCoin prg q y = false := by rw [footCoin_prg hP q y, romB_cart]; exact hfc
  have hfa' : footAxeAt prg q y = false := by rw [footAxeAt_prg hP q y, romB_cart]; exact hfa
  have hpe' : pipeEntryAt prg q y = false := by rw [pipeEntryAt_prg hP q y, romB_cart]; exact hpe
  have hsl' : springLand prg q y = false := by rw [springLand_prg hP q y, romB_cart]; exact hsl
  cases hw : bgcW.contains i
  · cases h4 : (i == 0x709 || i == 0x6DB || i == 0x786 || i == 0x70E)
    · rw [footApply_other q y hw, footCheck_ram_frame]
      simp only [footCheck_writes]
      revert hw hi h4
      simp only [bgcW, bgcOut, List.contains_cons, List.contains_nil, Bool.or_false]
      bv_decide
    · have : i = 0x709 ∨ i = 0x6DB ∨ i = 0x786 ∨ i = 0x70E := by revert h4; bv_decide
      rcases this with rfl | rfl | rfl | rfl
      · rw [foot_709 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl', footApply_other q y hw]
      · rw [foot_6DB y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl', footApply_other q y hw]
      · rw [foot_786 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl', footApply_other q y hw]
      · rw [foot_70E y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl', footApply_other q y hw]
  · have : i = 0x1D ∨ i = 0x490 ∨ i = 0xCE ∨ i = 0x9F ∨ i = 0x433 ∨ i = 0x484 ∨ i = 0x57 ∨ i = 0x785 ∨ i = 0x86 ∨
        i = 0x6D := by
      revert hw; simp only [bgcW, List.contains_cons, List.contains_nil, Bool.or_false]; bv_decide
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [foot_1D y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [lands_prg hP q y, springHold_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_490 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [impeded_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_CE y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [lands_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_9F y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [lands_prg hP q y, headSpeed_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_433 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [lands_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_484 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [lands_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_57 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [impeded_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_785 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [impeded_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_86 y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [impeded_prg hP q y, romB_cart]; simp [footApply]
    · rw [foot_6D y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl']
      simp only [impeded_prg hP q y, romB_cart]; simp [footApply]

theorem foot_pc_eq : footCheck_pc y 0xF5 q prg = bif impeded cart q y then 57226 else 56670 := by
  have hhc' : headCoin prg q y = false := by rw [headCoin_prg hP q y, romB_cart]; exact hhc
  have hhh' : headHit prg q y = false := by rw [headHit_prg hP q y, romB_cart]; exact hhh
  have hfc' : footCoin prg q y = false := by rw [footCoin_prg hP q y, romB_cart]; exact hfc
  have hfa' : footAxeAt prg q y = false := by rw [footAxeAt_prg hP q y, romB_cart]; exact hfa
  have hpe' : pipeEntryAt prg q y = false := by rw [pipeEntryAt_prg hP q y, romB_cart]; exact hpe
  have hsl' : springLand prg q y = false := by rw [springLand_prg hP q y, romB_cart]; exact hsl
  rw [foot_pc y 0xF5 q prg htbl httbl hhc' hhh' hfc' hfa' hpe' hsl', footPc, impeded_prg hP q y, romB_cart]

theorem foot_s_eq : footCheck_s y 0xF5 q prg = 0xF5 := by
  apply footCheck_stack_normal y 0xF5 q prg htbl
  rw [foot_pc_eq hP htbl httbl hhc hhh hfc hfa hpe hsl]
  cases impeded cart q y
  · exact Or.inl rfl
  · exact Or.inr rfl

end foot


theorem bgPreRam_eq (X : Ram) : bgPre_ram X = bgcPre X := funext (bgPre_ram_eq X)
theorem bgRam_eq (X : Ram) : bgRam X = bgcPre X := funext fun i => by
  unfold bgRam; rw [bgSize_ram_eq, bgPre_ram_eq]
theorem bgY_eq (X : Ram) : bgY X = bgcY (bgcPre X) := by
  unfold bgY; rw [bgSize_y_eq, bgPreRam_eq]

/-- What `bgcOk` says on the `bgcGo` path. -/
theorem ok_parts {X : Ram} (hg : bgcGo X = true) (hok : bgcOk X = true) :
    headCoin cart (bgcPre X) (bgcY (bgcPre X)) = false ∧ headHit cart (bgcPre X) (bgcY (bgcPre X)) = false ∧
    footCoin cart (bgcPre X) (bgcY (bgcPre X)) = false ∧ footAxeAt cart (bgcPre X) (bgcY (bgcPre X)) = false ∧
    pipeEntryAt cart (bgcPre X) (bgcY (bgcPre X)) = false ∧ springLand cart (bgcPre X) (bgcY (bgcPre X)) = false ∧
    (impeded cart (bgcPre X) (bgcY (bgcPre X)) = true ∨
      (noSideCoin cart (bgcSideRam (bgcPre X) (bgcY (bgcPre X))) = true ∧
       noSideClimb cart (bgcSideRam (bgcPre X) (bgcY (bgcPre X))) = true ∧
       noSidePipeEntry cart (bgcSideRam (bgcPre X) (bgcY (bgcPre X))) = true)) := by
  dsimp only [bgcOk] at hok
  rw [hg] at hok
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := hok
  refine ⟨a, b, c, d, e, f, ?_⟩
  rcases g with g | ⟨⟨g1, g2⟩, g3⟩
  · exact Or.inl g
  · exact Or.inr ⟨g1, g2, g3⟩


theorem bgFootRam_eq (prg : UInt16 → UInt8) (X : Ram) : bgFootRam 0xF5 prg X = footCheck_ram (bgcY (bgcPre X)) 0xF5 (bgcPre X) prg := by
  unfold bgFootRam; rw [bgY_eq, bgRam_eq, bgPre_s_eq, bgSize_s_eq]

theorem impedeRam_congr (a : UInt8) {F f : UInt16 → UInt8} (h : ∀ j, bgcOut j = false → F j = f j) {i : UInt16}
    (hi : bgcOut i = false) : impedeRam a F i = impedeRam a f i := by
  simp only [impedeRam, impedeInto, h 0x6D (by decide), h 0x86 (by decide), h 0x490 (by decide),
    h 0x57 (by decide), h i hi]

section paths
variable {prg : UInt16 → UInt8} (hP : PrgEq prg romB)
  (htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6)
  (httbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4)
  {X : Ram}
  (hhc : headCoin cart (bgcPre X) (bgcY (bgcPre X)) = false) (hhh : headHit cart (bgcPre X) (bgcY (bgcPre X)) = false)
  (hfc : footCoin cart (bgcPre X) (bgcY (bgcPre X)) = false) (hfa : footAxeAt cart (bgcPre X) (bgcY (bgcPre X)) = false)
  (hpe : pipeEntryAt cart (bgcPre X) (bgcY (bgcPre X)) = false)
  (hsl : springLand cart (bgcPre X) (bgcY (bgcPre X)) = false)
include hP htbl httbl hhc hhh hfc hfa hpe hsl

theorem foot_pc_X : footCheck_pc (bgY X) (bgSize_s (bgPre_s 0xF5)) (bgRam X) prg =
    bif impeded cart (bgcPre X) (bgcY (bgcPre X)) then 57226 else 56670 := by
  rw [bgY_eq, bgRam_eq, bgPre_s_eq, bgSize_s_eq, foot_pc_eq hP htbl httbl hhc hhh hfc hfa hpe hsl]

/-- Path B: the foot check ends in `ImpedePlayerMove`. -/
theorem impede_ram_eq (hg : bgcGo X = true) (himp : impeded cart (bgcPre X) (bgcY (bgcPre X)) = true)
    {i : UInt16} (hi : bgcOut i = false) : bgImpede_ram 0xF5 X prg i = bgcRaw X i := by
  unfold bgImpede_ram
  rw [bgPreRam_eq, bgSize_s_eq, bgPre_s_eq, bgSize_y_eq, show bgSize_ram (bgcPre X) = bgcPre X from
    funext (bgSize_ram_eq _), foot_eq hP htbl httbl hhc hhh hfc hfa hpe hsl hi]
  dsimp only [bgcRaw]
  rw [hg, himp]
  simp only [Bool.not_true, Bool.cond_false, Bool.cond_true]

variable (h754 : X 0x754 ≤ 1) (hg : bgcGo X = true) (hnimp : impeded cart (bgcPre X) (bgcY (bgcPre X)) = false)
include h754 hg hnimp

/-- Path C: the side check reads the same as the model's `bgcSideRam`. -/
theorem side_facts :
    let S := bgcSideRam (bgcPre X) (bgcY (bgcPre X))
    let F := footCheck_ram (bgcY (bgcPre X)) 0xF5 (bgcPre X) prg
    sideHitProbe cart S = sideHitProbe cart F ∧ sideOf cart S = sideOf cart F ∧
      sideBlocks cart S = sideBlocks cart F ∧ noSideCoin cart S = noSideCoin cart F ∧
      noSideClimb cart S = noSideClimb cart F ∧ noSidePipeEntry cart S = noSidePipeEntry cart F := by
  intro S F
  have hpc : footCheck_pc (bgcY (bgcPre X)) 0xF5 (bgcPre X) prg = 0xDD5E := by
    rw [foot_pc_eq hP htbl httbl hhc hhh hfc hfa hpe hsl, hnimp]; rfl
  have hA : AgM S F := by
    intro j hj
    have hne : (j == 0xEB) = false := by
      have := mcell_out hj; revert this; simp only [bgcOut]; bv_decide
    show bgcSideRam (bgcPre X) (bgcY (bgcPre X)) j = _
    simp only [bgcSideRam, hne, Bool.cond_false]
    exact (foot_eq hP htbl httbl hhc hhh hfc hfa hpe hsl (mcell_out hj)).symm
  have hS : S 0xEB = bbOffset romB (bgcY (bgcPre X)) := by
    show bgcSideRam (bgcPre X) (bgcY (bgcPre X)) 0xEB = _
    rw [sideRam_EB, romB_cart]
  have hF : S 0xEB = F 0xEB := by
    rw [hS]; show _ = footCheck_ram (bgcY (bgcPre X)) 0xF5 (bgcPre X) prg 0xEB
    rw [foot_eb _ _ _ _ hpc, bbOffset_prg hP]
  have hce : S 0xCE < 0xCF := by
    show bgcSideRam (bgcPre X) (bgcY (bgcPre X)) 0xCE < 0xCF
    rw [sideRam_CE]
    exact footApply_ce (q' := bgcPre X) (fun _ _ => rfl) (preCE (r' := X) (fun _ _ => rfl) h754 hg)
      (pre754 (r' := X) (fun _ _ => rfl) h754)
  exact side_agree hA hF (bgcY_lt _) hS hce

theorem side_ram_eq (w : UInt16 → UInt8) {i : UInt16} (hi : bgcOut i = false) :
    bgSide_ram w 0xF5 X prg i = bgcRaw X i := by
  obtain ⟨-, so, sb, -, -, -⟩ := side_facts hP htbl httbl hhc hhh hfc hfa hpe hsl h754 hg hnimp
  have hfe := fun j (hj : bgcOut j = false) => foot_eq hP htbl httbl hhc hhh hfc hfa hpe hsl hj
  unfold bgSide_ram
  rw [bgPreRam_eq, bgSize_s_eq, bgPre_s_eq, bgSize_y_eq, show bgSize_ram (bgcPre X) = bgcPre X from
    funext (bgSize_ram_eq _), foot_s_eq hP htbl httbl hhc hhh hfc hfa hpe hsl]
  have hsc : sideScratch 0xF5 i = false := by
    revert hi; simp only [sideScratch, stackAt, bgcOut]; bv_decide
  unfold sideRam
  rw [hsc, Bool.cond_false, sideBlocks_prg hP, sideOf_prg hP, romB_cart, ← so, ← sb]
  dsimp only [bgcRaw]
  rw [hg, hnimp]
  simp only [Bool.not_true, Bool.cond_false]
  cases sideBlocks cart (bgcSideRam (bgcPre X) (bgcY (bgcPre X)))
  · simp only [Bool.cond_false]; exact hfe i hi
  · simp only [Bool.cond_true]; exact impedeRam_congr _ hfe hi

end paths


/-! ## The code -/

/-- `ScrollSeg.codeAt_rom`, restated here so as not to import `ScrollSeg`. -/
theorem codeAt_rom' {s : Plain} (hc : Code Slice.rom s) {o : UInt16} {l : List UInt8}
    (hm : codeMatches (fun a => Slice.rom (a + 0x8000)) o l = true) (hl : o.toNat + l.length ≤ 0x8000) :
    CodeAt s.prg o l := by
  have h := codeAt_of_matches _ _ _ hm
  clear hm
  induction l generalizing o with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [List.length_cons] at hl
    refine ⟨?_, ih ?_ h2⟩
    · rw [← h1]
      exact Slice.code_prg hc o (by rw [UInt16.lt_iff_toNat_lt]; simp only [UInt16.reduceToNat]; omega)
    · have : (o + 1).toNat = o.toNat + 1 := by
        simp only [UInt16.toNat_add, UInt16.reduceToNat]; omega
      omega

theorem rom_bgc :
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5C64 bgPreCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5C98 bgSizeCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5CAB gbbAdrCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5CBA headChkCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5CF6 doFootCheckCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5F8B tileClassCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x63AD adderCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x63B0 blockBufferCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x1BDD getBlockBufferAddrCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5D1D chkFootCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5D44 landPlyrCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5F96 climbTilesCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5EBD invisibleTilesCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5EC4 landCalleesCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5EEE pipeTestCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5F4A [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5F4B impedeCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5D5E sideCheckCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5DFF stopPlayerMoveCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5EBD chkInvisibleCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5EDD chkJumpspringCode = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x315A jsrBgc = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5C97 [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5F8A [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5D9B [0x60] = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x5E02 [0x60] = true := by native_decide


/-- The adder offsets of the three boxes are below `$16` (`bgSide_call`'s `heb`). -/
theorem bbOff_lt {y : UInt8} (hy : y < 3) : bbOffset romB y < 0x16 := by
  rcases y3 hy with rfl | rfl | rfl <;> native_decide

/-! ## The return address on the stack -/

theorem pushB_6 (ram : Ram) : pushB ram 0x1F6 = 0x5C := rfl
theorem pushB_7 (ram : Ram) : pushB ram 0x1F7 = 0xB1 := rfl

theorem footStack (y : UInt8) (q prg : UInt16 → UInt8) {i : UInt16} (hi : i = 0x1F6 ∨ i = 0x1F7) :
    footCheck_ram y 0xF5 q prg i = q i := by
  rcases hi with rfl | rfl <;> exact footCheck_ram_frame _ _ _ _ _ (by unfold footCheck_writes; decide)

theorem sideStack (w : UInt16 → UInt8) (y : UInt8) (q prg : UInt16 → UInt8) {i : UInt16} (hi : i = 0x1F6 ∨ i = 0x1F7) :
    sideRam w 0xF5 prg (footCheck_ram y 0xF5 q prg) i = q i := by
  have hs : sideScratch 0xF5 i = false := by rcases hi with rfl | rfl <;> decide
  have hk : (i == 0x490 || i == 0x57 || i == 0x785 || i == 0x86 || i == 0x6D || i == 0) = false := by
    rcases hi with rfl | rfl <;> decide
  unfold sideRam
  rw [hs, Bool.cond_false]
  cases sideBlocks prg (footCheck_ram y 0xF5 q prg)
  · rw [Bool.cond_false, footStack y q prg hi]
  · rw [Bool.cond_true, impedeRam_other _ _ hk, footStack y q prg hi]

theorem stopB (stop : UInt16) (hs : stop = 0xB15D) : ∀ a : UInt16, (0x9BDD ≤ a && a ≤ 0x9BF5 || a == 0xBCED ||
    0xDC64 ≤ a && a ≤ 0xDFB8 || 0xE3B0 ≤ a && a ≤ 0xE431) = true → a ≠ stop := by
  intro a h e; subst hs e; revert h; decide

/-! ## The composition -/

set_option maxHeartbeats 8000000 in
/-- **Step (c).** `jsr PlayerBGCollision` at `$B15A` to the `rts` back at `$B15D`, on the covered paths (`bgcOk`):
the RAM is `bgcApply` outside `bgcOut`, `S` is back at `$F7`, `bad` unchanged. -/
theorem bgc_plain (s : Plain) (hc : Code Slice.rom s) (hpc : s.regs.pc = 0xB15A) (hs : s.regs.s = 0xF7)
    (hI : (s.regs.p &&& 4 == 0) = false) (hok : bgcOk s.ram = true) (h754 : s.ram 0x754 ≤ 1) :
    ∃ a' x' y' p' c' R, ((CPU.runTo (σ := Plain) 0xB15D 1210).run s).2 =
      ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, R, s.prg, c', s.bad⟩ ∧ (p' &&& 4 == 0) = false ∧
      ∀ i, bgcOut i = false → R i = bgcApply s.ram i := by
  obtain ⟨⟨pc, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩ := s
  dsimp only at hpc hs hI hok h754 ⊢
  subst hpc hs
  have hP : PrgEq prg romB := prgEq_of_code hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22,
    c23, c24, c25, c26⟩ := rom_bgc
  have k1 : CodeAt prg 0x5C64 bgPreCode := codeAt_rom' hc c1 (Nat.le_of_ble_eq_true rfl)
  have k2 : CodeAt prg 0x5C98 bgSizeCode := codeAt_rom' hc c2 (Nat.le_of_ble_eq_true rfl)
  have k3 : CodeAt prg 0x5CAB gbbAdrCode := codeAt_rom' hc c3 (Nat.le_of_ble_eq_true rfl)
  have k4 : CodeAt prg 0x5CBA headChkCode := codeAt_rom' hc c4 (Nat.le_of_ble_eq_true rfl)
  have k5 : CodeAt prg 0x5CF6 doFootCheckCode := codeAt_rom' hc c5 (Nat.le_of_ble_eq_true rfl)
  have k6 : CodeAt prg 0x5F8B tileClassCode := codeAt_rom' hc c6 (Nat.le_of_ble_eq_true rfl)
  have k7 : CodeAt prg 0x63AD adderCode := codeAt_rom' hc c7 (Nat.le_of_ble_eq_true rfl)
  have k8 : CodeAt prg 0x63B0 blockBufferCode := codeAt_rom' hc c8 (Nat.le_of_ble_eq_true rfl)
  have k9 : CodeAt prg 0x1BDD getBlockBufferAddrCode := codeAt_rom' hc c9 (Nat.le_of_ble_eq_true rfl)
  have k10 : CodeAt prg 0x5D1D chkFootCode := codeAt_rom' hc c10 (Nat.le_of_ble_eq_true rfl)
  have k11 : CodeAt prg 0x5D44 landPlyrCode := codeAt_rom' hc c11 (Nat.le_of_ble_eq_true rfl)
  have k12 : CodeAt prg 0x5F96 climbTilesCode := codeAt_rom' hc c12 (Nat.le_of_ble_eq_true rfl)
  have k13 : CodeAt prg 0x5EBD invisibleTilesCode := codeAt_rom' hc c13 (Nat.le_of_ble_eq_true rfl)
  have k14 : CodeAt prg 0x5EC4 landCalleesCode := codeAt_rom' hc c14 (Nat.le_of_ble_eq_true rfl)
  have k15 : CodeAt prg 0x5EEE pipeTestCode := codeAt_rom' hc c15 (Nat.le_of_ble_eq_true rfl)
  have k16 : CodeAt prg 0x5F4A [0x60] := codeAt_rom' hc c16 (Nat.le_of_ble_eq_true rfl)
  have k17 : CodeAt prg 0x5F4B impedeCode := codeAt_rom' hc c17 (Nat.le_of_ble_eq_true rfl)
  have k18 : CodeAt prg 0x5D5E sideCheckCode := codeAt_rom' hc c18 (Nat.le_of_ble_eq_true rfl)
  have k19 : CodeAt prg 0x5DFF stopPlayerMoveCode := codeAt_rom' hc c19 (Nat.le_of_ble_eq_true rfl)
  have k20 : CodeAt prg 0x5EBD chkInvisibleCode := codeAt_rom' hc c20 (Nat.le_of_ble_eq_true rfl)
  have k21 : CodeAt prg 0x5EDD chkJumpspringCode := codeAt_rom' hc c21 (Nat.le_of_ble_eq_true rfl)
  have k22 : CodeAt prg 0x315A jsrBgc := codeAt_rom' hc c22 (Nat.le_of_ble_eq_true rfl)
  have k23 : CodeAt prg 0x5C97 [0x60] := codeAt_rom' hc c23 (Nat.le_of_ble_eq_true rfl)
  have k24 : CodeAt prg 0x5F8A [0x60] := codeAt_rom' hc c24 (Nat.le_of_ble_eq_true rfl)
  have k25 : CodeAt prg 0x5D9B [0x60] := codeAt_rom' hc c25 (Nat.le_of_ble_eq_true rfl)
  have k26 : CodeAt prg 0x5E02 [0x60] := codeAt_rom' hc c26 (Nat.le_of_ble_eq_true rfl)
  clear c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26
  have r16 : prg 0x5F4A = 0x60 := by simp only [CodeAt] at k16; exact k16.1
  have r23 : prg 0x5C97 = 0x60 := by simp only [CodeAt] at k23; exact k23.1
  have r24 : prg 0x5F8A = 0x60 := by simp only [CodeAt] at k24; exact k24.1
  have r25 : prg 0x5D9B = 0x60 := by simp only [CodeAt] at k25; exact k25.1
  have r26 : prg 0x5E02 = 0x60 := by simp only [CodeAt] at k26; exact k26.1
  have htbl : prg 0x5F96 = 0x24 ∧ prg 0x5F97 = 0x6D ∧ prg 0x5F98 = 0x8A ∧ prg 0x5F99 = 0xC6 := by
    have h := k12
    simp only [CodeAt, climbTilesCode, UInt16.reduceAdd] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have httbl : prg 0x5F8B = 0x10 ∧ prg 0x5F8C = 0x61 ∧ prg 0x5F8D = 0x88 ∧ prg 0x5F8E = 0xC4 := by
    have h := k6
    simp only [CodeAt, tileClassCode, UInt16.reduceAdd] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have h7X : pushB ram 0x754 ≤ 1 := by rw [pushB_other ram (by decide)]; exact h754
  have hokX : bgcOk (pushB ram) = true := by rw [bgcOk_agree (pushB_agree ram) h7X]; exact hok
  have back : ∀ i, bgcOut i = false → bgcApply ram i = bgcRaw (pushB ram) i := fun i hi => by
    rw [← bgcApply_pushB ram h754 hi, bgcApply_raw _ hi]
  obtain ⟨j0, a1, x1, y1, p1, cy1, e0, hI1⟩ :=
    jsr_call 0xB15D (fun a h e => by subst e; revert h; decide) 1205 a x y p ram prg cyc bad k22 hI
  rw [show (1210 : Nat) = 1205 + 5 from rfl, e0]
  cases hg : bgcGo (pushB ram)
  · -- the prologue's exit
    have hpre : bgPre_pc (pushB ram) = 56471 := by rw [bgPre_pc_eq, hg]; rfl
    obtain ⟨j1, p2, e1, hI2⟩ := bgPre_exit_call 0xB15D (fun a h e => by subst e; revert h; decide) (j0 + 1165)
      a1 x1 y1 0xF5 p1 (pushB ram) prg cy1 bad k1 hI1 hpre
    rw [show j0 + 1205 = j0 + 1165 + 40 by omega, e1, bgPre_s_eq, bgPre_bad.eq_1]
    have h6 : bgPre_ram (pushB ram) 0x1F6 = 0x5C := by
      rw [bgPre_ram_eq, bgcPre_other _ (by decide) (by decide)]; rfl
    have h7 : bgPre_ram (pushB ram) 0x1F7 = 0xB1 := by
      rw [bgPre_ram_eq, bgcPre_other _ (by decide) (by decide)]; rfl
    obtain ⟨j2, a3, x3, y3, p3, cy3, e2, hI3⟩ := rts_pre 0xB15D (fun a h e => by subst e; revert h; decide)
      (j1 + j0 + 1160) (bgPre_a (pushB ram)) (bgPre_x x1) (bgPre_y y1 (pushB ram)) p2 (bgPre_ram (pushB ram)) prg
      (bgPre_cyc (pushB ram) cy1) bad r23 h6 h7 hI2
    rw [show j1 + (j0 + 1165) = j1 + j0 + 1160 + 5 by omega, e2]
    refine ⟨a3, x3, y3, p3, cy3, _, runTo_snd_at_stop _ _ (by rfl), hI3, fun i hi => ?_⟩
    rw [back i hi, bgPre_ram_eq]
    dsimp only [bgcRaw]
    rw [hg]
    simp only [Bool.not_false, Bool.cond_true]
  · obtain ⟨hhc, hhh, hfc, hfa, hpe, hsl, hside⟩ := ok_parts hg hokX
    have hgo : bgPre_pc (pushB ram) = 56472 := by rw [bgPre_pc_eq, hg]; rfl
    have ehc : headCoin prg (bgRam (pushB ram)) (bgY (pushB ram)) = false := by
      rw [bgRam_eq, bgY_eq, headCoin_prg hP, romB_cart]; exact hhc
    have ehh : headHit prg (bgRam (pushB ram)) (bgY (pushB ram)) = false := by
      rw [bgRam_eq, bgY_eq, headHit_prg hP, romB_cart]; exact hhh
    have efc : footCoin prg (bgRam (pushB ram)) (bgY (pushB ram)) = false := by
      rw [bgRam_eq, bgY_eq, footCoin_prg hP, romB_cart]; exact hfc
    have efa : footAxeAt prg (bgRam (pushB ram)) (bgY (pushB ram)) = false := by
      rw [bgRam_eq, bgY_eq, footAxeAt_prg hP, romB_cart]; exact hfa
    have epe : pipeEntryAt prg (bgRam (pushB ram)) (bgY (pushB ram)) = false := by
      rw [bgRam_eq, bgY_eq, pipeEntryAt_prg hP, romB_cart]; exact hpe
    have hfoot := foot_pc_X hP htbl httbl hhc hhh hfc hfa hpe hsl
    cases himp : impeded cart (bgcPre (pushB ram)) (bgcY (bgcPre (pushB ram)))
    · -- the side check
      rw [himp, Bool.cond_false] at hfoot
      have hn : noSideCoin cart (bgcSideRam (bgcPre (pushB ram)) (bgcY (bgcPre (pushB ram)))) = true ∧
          noSideClimb cart (bgcSideRam (bgcPre (pushB ram)) (bgcY (bgcPre (pushB ram)))) = true ∧
          noSidePipeEntry cart (bgcSideRam (bgcPre (pushB ram)) (bgcY (bgcPre (pushB ram)))) = true := by
        rcases hside with h | h
        · rw [himp] at h; exact absurd h Bool.false_ne_true
        · exact h
      obtain ⟨n1, n2, n3⟩ := hn
      obtain ⟨-, -, -, s4, s5, s6⟩ := side_facts hP htbl httbl hhc hhh hfc hfa hpe hsl h7X hg himp
      have hpcF : footCheck_pc (bgcY (bgcPre (pushB ram))) 0xF5 (bgcPre (pushB ram)) prg = 0xDD5E := by
        rw [foot_pc_eq hP htbl httbl hhc hhh hfc hfa hpe hsl, himp]; rfl
      have heb : bgFootRam 0xF5 prg (pushB ram) 0xEB < 0x16 := by
        rw [bgFootRam_eq, foot_eb _ _ _ _ hpcF, bbOffset_prg hP]; exact bbOff_lt (bgcY_lt _)
      have ecn : noSideCoin prg (bgFootRam 0xF5 prg (pushB ram)) = true := by
        rw [bgFootRam_eq, noSideCoin_prg hP, romB_cart, ← s4]; exact n1
      have ecl : noSideClimb prg (bgFootRam 0xF5 prg (pushB ram)) = true := by
        rw [bgFootRam_eq, noSideClimb_prg hP, romB_cart, ← s5]; exact n2
      have epp : noSidePipeEntry prg (bgFootRam 0xF5 prg (pushB ram)) = true := by
        rw [bgFootRam_eq, noSidePipeEntry_prg hP, romB_cart, ← s6]; exact n3
      obtain ⟨j1, p2, a2, x2, y2, cy2, w, e1, hI2⟩ := bgSide_call 0xB15D (stopB _ rfl) (j0 + 5) a1 x1 y1 0xF5 p1
        (pushB ram) prg cy1 bad k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 r16 k17 k18 k19 k20 k21 hI1 hgo
        ehc ehh efc efa epe hfoot heb ecn ecl epp
      have hsS := (background_stack_normal 0xF5 (pushB ram) prg k12 (Or.inl hfoot)).1
      rw [show j0 + 1205 = j0 + 5 + 1200 by omega, e1, hsS, bgSide_bad.eq_1, footCheck_bad_eq, bgSize_bad.eq_1,
        bgPre_bad.eq_1]
      have hst : ∀ i, (i = 0x1F6 ∨ i = 0x1F7) → bgSide_ram w 0xF5 (pushB ram) prg i = pushB ram i := by
        intro i hi
        unfold bgSide_ram
        rw [bgPreRam_eq, bgSize_s_eq, bgPre_s_eq, bgSize_y_eq, show bgSize_ram (bgcPre (pushB ram)) = bgcPre (pushB ram)
          from funext (bgSize_ram_eq _), foot_s_eq hP htbl httbl hhc hhh hfc hfa hpe hsl, sideStack w _ _ prg hi]
        rcases hi with rfl | rfl <;> exact bgcPre_other _ (by decide) (by decide)
      have h6 := hst 0x1F6 (Or.inl rfl)
      have h7 := hst 0x1F7 (Or.inr rfl)
      rw [pushB_6] at h6
      rw [pushB_7] at h7
      have hR : ∀ i, bgcOut i = false → bgSide_ram w 0xF5 (pushB ram) prg i = bgcApply ram i := fun i hi => by
        rw [back i hi, side_ram_eq hP htbl httbl hhc hhh hfc hfa hpe hsl h7X hg himp w hi]
      cases hc0 : bgSide_c0 0xF5 (pushB ram) prg
      · rw [bgSide_pc.eq_1, hc0, Bool.cond_false]
        obtain ⟨j2, a3, x3, y3, p3, cy3, e2, hI3⟩ := rts_side1 0xB15D (fun a h e => by subst e; revert h; decide)
          (j1 + j0) a2 x2 y2 p2 (bgSide_ram w 0xF5 (pushB ram) prg) prg cy2 bad r25 h6 h7 hI2
        rw [show j1 + (j0 + 5) = j1 + j0 + 5 by omega, e2]
        exact ⟨a3, x3, y3, p3, cy3, _, runTo_snd_at_stop _ _ (by rfl), hI3, hR⟩
      · rw [bgSide_pc.eq_1, hc0, Bool.cond_true]
        obtain ⟨j2, a3, x3, y3, p3, cy3, e2, hI3⟩ := rts_side2 0xB15D (fun a h e => by subst e; revert h; decide)
          (j1 + j0) a2 x2 y2 p2 (bgSide_ram w 0xF5 (pushB ram) prg) prg cy2 bad r26 h6 h7 hI2
        rw [show j1 + (j0 + 5) = j1 + j0 + 5 by omega, e2]
        exact ⟨a3, x3, y3, p3, cy3, _, runTo_snd_at_stop _ _ (by rfl), hI3, hR⟩
    · -- `ImpedePlayerMove`
      rw [himp, Bool.cond_true] at hfoot
      obtain ⟨j1, p2, e1, hI2⟩ := bgImpede_call 0xB15D (stopB _ rfl) (j0 + 5) a1 x1 y1 0xF5 p1
        (pushB ram) prg cy1 bad k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 r16 k17 hI1 hgo
        ehc ehh efc efa epe hfoot
      have hsI := (background_stack_normal 0xF5 (pushB ram) prg k12 (Or.inr hfoot)).2
      rw [show j0 + 1205 = j0 + 5 + 1200 by omega, e1, hsI, bgImpede_bad.eq_1, footCheck_bad_eq, bgSize_bad.eq_1,
        bgPre_bad.eq_1, bgImpede_pc.eq_1]
      have hst : ∀ i, (i = 0x1F6 ∨ i = 0x1F7) → bgImpede_ram 0xF5 (pushB ram) prg i = pushB ram i := by
        intro i hi
        unfold bgImpede_ram
        rw [bgPreRam_eq, bgSize_s_eq, bgPre_s_eq, bgSize_y_eq, show bgSize_ram (bgcPre (pushB ram)) = bgcPre (pushB ram)
          from funext (bgSize_ram_eq _), footStack _ _ prg hi]
        rcases hi with rfl | rfl <;> exact bgcPre_other _ (by decide) (by decide)
      have h6 := hst 0x1F6 (Or.inl rfl)
      have h7 := hst 0x1F7 (Or.inr rfl)
      rw [pushB_6] at h6
      rw [pushB_7] at h7
      obtain ⟨j2, a3, x3, y3, p3, cy3, e2, hI3⟩ := rts_imp 0xB15D (fun a h e => by subst e; revert h; decide)
        (j1 + j0) (bgImpede_a 0xF5 (pushB ram) prg) (bgImpede_x 0xF5 (pushB ram) prg)
        (bgImpede_y 0xF5 (pushB ram) prg) p2 (bgImpede_ram 0xF5 (pushB ram) prg) prg
        (bgImpede_cyc 0xF5 (pushB ram) prg cy1) bad r24 h6 h7 hI2
      rw [show j1 + (j0 + 5) = j1 + j0 + 5 by omega, e2]
      refine ⟨a3, x3, y3, p3, cy3, _, runTo_snd_at_stop _ _ (by rfl), hI3, fun i hi => ?_⟩
      rw [back i hi, impede_ram_eq hP htbl httbl hhc hhh hfc hfa hpe hsl hg himp hi]

end Smb.Sim.Bgc
