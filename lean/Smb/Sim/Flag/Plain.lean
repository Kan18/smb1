import Smb.Data.ProofRom
import Smb.Routine.FlagPost
import Smb.Model.Play.Flag
import Smb.Sim.Bgc.Plain
import Smb.Sim.Committed

/-!
# `FlagpoleRoutine` from the `jsr` at `$AF32` to `FPGfx` (`$B8AC`), `Plain`

* `flag_go`: the `jsr` and `$B855`-`$B898` with the flag in slot 5, off the score path, by `sym_run` (stops at
  `$B8AC`; the score path's `$B899` is refuted from `hns`). Any `$41C`, `$10E`, `$10D`, `bad`, A, X, Y.
* `flag_plain_ns`: from a `Plain` state with the ROM: not sliding, or the slide step. `S` = `$F7`, `X` = 5, `bad`
  unchanged, RAM = `flagApply` outside `flagOut` (scratch, stack area).
* `FlagScorePlain`: the score path (`GiveFPScr`, `AddToScore` = `DigitsMathRoutine` + W6 + the blank store),
  **stated, not proved**: a named hypothesis for callers.

`FlagPost.flagpole_reach` is not used: its summary is existential in the end state and names only the pc, `bad`,
`$0E` and `$D4`, so the other cells could not be recovered from it; `flag_go` runs the same code with the whole
RAM as its end state.
-/
namespace Smb.Sim.Flag
open Smb Smb.Routine Smb.Routine.FlagPost Smb.Model.Play Smb.Abs Smb.Symbolic

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def jsrFlag : List UInt8 := smbPrg% 0xAF32 3

/-- The RAM at `$B8AC` on the two covered paths: the return address `$AF34` pushed, `$08` := 5, and the step when
sliding (not done). -/
def flagRawNS (ram : UInt16 → UInt8) : UInt16 → UInt8 := fun i =>
  bif i == 0x1F9 then 0xAF else bif i == 0x1F8 then 0x34 else bif i == 0x08 then 5 else
  bif ram 0x0E == 4 && ram 0x1D == 3 then
    (bif i == 0x41C then ram 0x41C - 1
     else bif i == 0xD4 then ram 0xD4 + 1 + (bif ram 0x41C != 0 then 1 else 0)
     else bif i == 0x10E then ram 0x10E + 1
     else bif i == 0x10D then ram 0x10D - 1 - (bif ram 0x10E != 0xFF then 1 else 0)
     else ram i)
  else ram i

set_option linter.unusedVariables false in
theorem flag_go (stop : UInt16)
    (hstop : ∀ a : UInt16, (a == 0xAF32 || (0xB855 ≤ a && a ≤ 0xB898)) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x2F32 jsrFlag) (hcode : CodeAt prg 0x3855 flagpoleCode) (hI : (p &&& 4 == 0) = false)
    (hfl : ram 0x1B = 0x30)
    (hns : (ram 0x0E == 4 && ram 0x1D == 3 && (0xAA ≤ ram 0xD4 || 0xA2 ≤ ram 0xCE)) = false) :
    ∃ j a' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xAF32, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB8AC, a', 5, y', 0xF7, p'⟩, flagRawNS ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrFlag, flagpoleCode, UInt16.reduceAdd] at hj hcode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 45)).run ⟨⟨0xAF32, a, x, y, 0xF9, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hcode, hI, hfl, hns] until [0xB8AC, 0xB899]
  all_goals
    intros
    clear hj hcode
    subst hrun
    subst_vars
    first
      | (exfalso; simp only [bne] at *; bv_decide (config := { enums := false }))
      | call_finish [flagRawNS]

#print axioms flag_go

/-- The cells the `Plain` run may leave different from `flagApply`: scratch and the stack area. -/
def flagOut (i : UInt16) : Bool := i ≤ 7 || (0x1E0 ≤ i && i ≤ 0x1F9)

theorem cond_app {α β : Type} (c : Bool) (f g : α → β) (i : α) : (bif c then f else g) i = bif c then f i else g i := by
  cases c <;> rfl

theorem flagApply_ns (r : Ram) (hns : (flagSliding r && flagDone r) = false) :
    flagApply r = bif flagSliding r then flagStep (setR r 0x08 5) else setR r 0x08 5 := by
  unfold flagApply
  cases h1 : flagSliding r <;> cases h2 : flagDone r <;> simp_all

theorem flagRawNS_eq (ram : UInt16 → UInt8) (hfl : ram 0x1B = 0x30)
    (hns : (flagSliding ram && flagDone ram) = false) (i : UInt16) (hi : flagOut i = false) :
    flagRawNS ram i = flagApply ram i := by
  rw [flagApply_ns ram hns, cond_app]
  simp only [flagSliding, flagHere, flagDone, hfl] at hns
  simp only [flagOut] at hi
  simp only [flagRawNS, flagStep, setR, flagSliding, flagHere, hfl, bne, ← Bool.cond_decide]
  revert hns hi
  bv_decide (config := { enums := false })

theorem rom_flag :
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x2F32 jsrFlag = true ∧
    codeMatches (fun a => Slice.rom (a + 0x8000)) 0x3855 flagpoleCode = true := by native_decide

/-- **`flag_plain`, not sliding and the slide step.** `jsr FlagpoleRoutine` at `$AF32` to `FPGfx` (`$B8AC`): `S` =
`$F7`, `X` = 5, `bad` unchanged, the RAM is `flagApply` outside scratch and the stack area. -/
theorem flag_plain_ns (s : Plain) (hc : Code Slice.rom s) (hpc : s.regs.pc = 0xAF32) (hs : s.regs.s = 0xF9)
    (hI : (s.regs.p &&& 4 == 0) = false) (hfl : flagHere s.ram = true)
    (hns : (flagSliding s.ram && flagDone s.ram) = false) :
    ∃ a' y' p' c' R, ((CPU.runTo (σ := Plain) 0xB8AC 45).run s).2 =
      ⟨⟨0xB8AC, a', 5, y', 0xF7, p'⟩, R, s.prg, c', s.bad⟩ ∧ (p' &&& 4 == 0) = false ∧
      R 0x1F8 = 0x34 ∧ R 0x1F9 = 0xAF ∧ ∀ i, flagOut i = false → R i = flagApply s.ram i := by
  obtain ⟨⟨pc, a, x, y, sp, p⟩, ram, prg, cyc, bad⟩ := s
  dsimp only at hpc hs hI hfl hns ⊢
  subst hpc hs
  obtain ⟨c1, c2⟩ := rom_flag
  have k1 : CodeAt prg 0x2F32 jsrFlag := Bgc.codeAt_rom' hc c1 (Nat.le_of_ble_eq_true rfl)
  have k2 : CodeAt prg 0x3855 flagpoleCode := Bgc.codeAt_rom' hc c2 (Nat.le_of_ble_eq_true rfl)
  clear c1 c2
  have h1B : ram 0x1B = 0x30 := by simpa [flagHere] using hfl
  have hns' : (ram 0x0E == 4 && ram 0x1D == 3 && (0xAA ≤ ram 0xD4 || 0xA2 ≤ ram 0xCE)) = false := by
    revert hns; simp only [flagSliding, flagHere, flagDone, h1B]; bv_decide
  obtain ⟨j, a', y', p', c', e, hI'⟩ := flag_go 0xB8AC (fun a h e => by subst e; revert h; decide) 0 a x y p ram prg
    cyc bad k1 k2 hI h1B hns'
  rw [show (45 : Nat) = 0 + 45 from rfl, e]
  exact ⟨a', y', p', c', _, runTo_snd_at_stop _ _ (by rfl), hI', rfl, rfl, fun i hi => flagRawNS_eq ram h1B hns i hi⟩

#print axioms flag_plain_ns

/-- **The score path, stated (not proved).** With `flagOk` (`$753` = 0, `$10F` ≤ 4), from `$AF32` the run reaches
`$B8AC` with `S` = `$F7`, `X` = 5, `bad` unchanged; RAM = `flagApply` outside `flagOut` and the page `$300`-`$3FF`;
the upload buffer stays `Committed` (W6's two records, selectors 3 and 1 from `A` = `$BBFC[0]` = 2, and the
leading-zero blank at `$2FB + [$300]`, as `w6C_8F06` post gives in the `RunC` form). -/
def FlagScorePlain (lim1 lim2 : Nat) : Prop :=
  ∀ s : Plain, Code Slice.rom s → s.regs.pc = 0xAF32 → s.regs.s = 0xF9 → (s.regs.p &&& 4 == 0) = false →
    flagHere s.ram = true → (flagSliding s.ram && flagDone s.ram) = true → flagOk s.ram = true →
    Committed.Committed lim1 lim2 s.ram →
    ∃ N a' y' p' c' R, ((CPU.runTo (σ := Plain) 0xB8AC N).run s).2 =
      ⟨⟨0xB8AC, a', 5, y', 0xF7, p'⟩, R, s.prg, c', s.bad⟩ ∧ (p' &&& 4 == 0) = false ∧
      (∀ i, flagOut i = false → (i < 0x300 ∨ 0x3FF < i) → R i = flagApply s.ram i) ∧
      Committed.Committed lim1 lim2 R

end Smb.Sim.Flag
