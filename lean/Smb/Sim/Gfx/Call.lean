import Smb.Data.ProofRom
import Smb.Routine.Common
import Smb.Model.Play.Gfx

/-!
# `PlayerGfxHandler` up to `RenderPlayerSub`'s `sta $05` (`$EFC6`): the model cells, by symbolic execution

From the `jsr PlayerGfxHandler` at `$AF16` (S = `$F9`), not on a blink skip (`gfxBlink`), the run reaches `$EFC6`
(just after `RenderPlayerSub` stored `$755`) with

* the model's RAM `gfxApply ram` on every cell but the scratch `$00`-`$07`, the stack `$1F0`-`$1F9` and
  `PlayerGfxOffset` `$6D5` (`p1Free`);
* `$07` = 4 (the row count), and the return addresses: `$AF18` at `$1F8`/`$1F9`, `$EF4C` (from `$EF4A`) at the
  top; S = `$F5`, or `$F3` with `$EF0B` (from `$EF09`) below it when swimming (`gfxSwim`).

No `Stage` import: the composition is `Smb.Sim.Gfx.Seg`.
-/
namespace Smb.Sim.Gfx
open Smb.Routine Smb.Model.Play

/-- `$AF16`: `jsr PlayerGfxHandler`. -/
def jsrGfx : List UInt8 := smbPrg% 0xAF16 3
/-- `$EEE9`-`$EF4C`: the handler up to `jsr RenderPlayerSub`. -/
def gfxHead : List UInt8 :=
  smbPrg% 0xEEE9 100
/-- `$EFBE`-`$EFC5`: `RenderPlayerSub` up to `$EFC6`. -/
def rpsHead : List UInt8 := smbPrg% 0xEFBE 8
/-- `$EFEC`-`$F09B`: `PlayerGfxProcessing`, `$F062`, the animation step `$F06F`, `$F091`. -/
def gfxProcCode : List UInt8 :=
  smbPrg% 0xEFEC 176
/-- `$F0B0`-`$F0E8`: the size-change animation and its offset. -/
def gfxSizeCode : List UInt8 :=
  smbPrg% 0xF0B0 57

/-- Swimming (`$EF09`): the handler calls `$EF34` from one level deeper. -/
def gfxSwim (r : Ram) : Bool := r 0x0E != 0x0B && r 0x70B == 0 && r 0x704 != 0 && r 0x1D != 0

/-- The cells phase 1 writes outside the model: scratch, stack, `$6D5`. -/
def p1Free (i : UInt16) : Bool := i < 8 || (0x1F0 ≤ i && i ≤ 0x1F9) || i == 0x6D5

/-- The stack at `$EFC6`. -/
def stk1 (sw : Bool) (s : UInt8) (R : Ram) : Bool :=
  bif sw then s == 0xF3 && R 0x1F4 == 0x4C && R 0x1F5 == 0xEF && R 0x1F6 == 0x0B && R 0x1F7 == 0xEF
  else s == 0xF5 && R 0x1F6 == 0x4C && R 0x1F7 == 0xEF

theorem set_bif (r : Ram) (a : UInt16) (v : UInt8) : r.set a v = fun i => bif i == a then v else r i := by
  funext i; unfold Ram.set; by_cases h : i = a <;> simp [h]

set_option linter.unusedVariables false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
theorem gfx_call (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x2F16 jsrGfx) (hh : CodeAt prg 0x6EE9 gfxHead) (hr : CodeAt prg 0x6FBE rpsHead)
    (hp : CodeAt prg 0x6FEC gfxProcCode) (hs : CodeAt prg 0x70B0 gfxSizeCode)
    (hI : (p &&& 4 == 0) = false) (hnb : gfxBlink ram = false) :
    ∃ j a' x' y' s' p' c' R, ((CPU.runTo (σ := Plain) 0xEFC6 (m + 300)).run ⟨⟨0xAF16, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo 0xEFC6 (j + m)).run ⟨⟨0xEFC6, a', x', y', s', p'⟩, R, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false ∧ R 0x07 = 4 ∧ R 0x1F8 = 0x18 ∧ R 0x1F9 = 0xAF ∧ stk1 (gfxSwim ram) s' R = true ∧
      ∀ i, p1Free i = false → R i = gfxApply ram i := by
  simp only [CodeAt, jsrGfx, gfxHead, rpsHead, gfxProcCode, gfxSizeCode, UInt16.reduceAdd] at hj hh hr hp hs
  simp only [gfxBlink, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hnb
  generalize hrun : ((CPU.runTo (σ := Plain) 0xEFC6 (m + 300)).run ⟨⟨0xAF16, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 = f
  rcases hnb with hb | hb <;> sym_run hrun [hj, hh, hr, hp, hs, hI, hb] until [0xEFC6, 0xAF19]
  all_goals
    intros
    clear hj hh hr hp hs
    subst hrun
    subst_vars
    (try simp only [bne] at *)
  -- the blink skip (`$EEF1` → `rts` → `$AF19`) contradicts `hb`
  all_goals first
    | (exfalso; bv_decide (config := { enums := false }))
    | skip
  all_goals
    call_fuel
    repeat apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 2
      all_goals (try congr 1)
      all_goals first
        | rfl
        | bv_decide (config := { enums := false })
    all_goals first
      | bv_decide (config := { enums := false })
      | (sym_exec [bne, stk1, gfxSwim]; fun_congr; bv_decide (config := { enums := false }))
      | (intro i hi
         simp only [p1Free] at hi
         sym_exec [bne, gfxApply, gfxBlink, gfxSize, gfxProc, gfxAnim, set_bif]
         fun_congr
         bv_decide (config := { enums := false }))

end Smb.Sim.Gfx
