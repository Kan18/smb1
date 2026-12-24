import Smb.Data.ProofRom
import Smb.Sim.Bgc.Rom

/-!
# `PlayerBGCollision` from the `jsr` at `$B15A` to the `rts` back to `$B15D` (`Plain`), readable pieces

The prologue's summary as `bgcPre`/`bgcGo`/`bgcY` (`bgPre_ram_eq`, `bgPre_pc_eq`, `bgSize_*`), the `bad` flag
(no page-crossing table read on these paths: `footCheck_bad_eq`), `$EB` after the foot check, and the `jsr`/`rts`
steps around the call theorems.
-/
namespace Smb.Sim.Bgc
open Smb.Routine Smb.Model.Play

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem romB_cart : romB = cart := rfl

/-! ## The prologue -/

theorem bgPre_ram_eq (ram : UInt16 → UInt8) (i : UInt16) : bgPre_ram ram i = bgcPre ram i := by
  simp only [bgPre_ram, bgPre_c0, bgPre_c1, bgPre_c2, bgPre_c3, bgPre_c4, bgPre_c5, bgPre_c6, bgPre_c7, bgPre_c8,
    bgPre_c9, bgPre_c10, bgPre_c11, bgPre_c12, bgPre_c13, bgcPre, bgcEnter]
  sym_exec [bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

theorem bgPre_pc_eq (ram : UInt16 → UInt8) : bgPre_pc ram = bif bgcGo ram then 0xDC98 else 0xDC97 := by
  simp only [bgPre_pc, bgPre_c0, bgPre_c1, bgPre_c2, bgPre_c3, bgPre_c4, bgPre_c5, bgPre_c6, bgPre_c7, bgPre_c8,
    bgPre_c9, bgPre_c10, bgPre_c11, bgPre_c12, bgPre_c13, bgcGo, bgcEnter]
  sym_exec [bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

theorem bgSize_ram_eq (ram : UInt16 → UInt8) (i : UInt16) : bgSize_ram ram i = ram i := by
  apply bgSize_ram_frame; simp [bgSize_writes]

theorem bgSize_y_eq (ram : UInt16 → UInt8) : bgSize_y ram = bgcY ram := by
  simp only [bgSize_y, bgSize_c0, bgSize_c1, bgcY, bne]
  bv_decide (config := { enums := false })

/-! ## `bad` -/

theorem chkFoot_bad_eq (a : UInt8) (b : Bool) : chkFoot_bad a b = b := by
  simp only [chkFoot_bad]; bv_decide

theorem footCheck_bad_eq (y sp : UInt8) (ram prg : UInt16 → UInt8) (b : Bool) : footCheck_bad y sp ram prg b = b := by
  simp only [footCheck_bad, chkFoot_bad_eq]
  repeat (first | rfl | (split <;> rfl))
  all_goals (cases footCheck_c0 y sp ram prg <;> simp)

/-! ## `$EB` after the foot check -/

/-- `$EB` after the foot check, on its way to the side check, is the box's adder offset. -/
theorem foot_eb (y sp : UInt8) (ram prg : UInt16 → UInt8)
    (hpc : footCheck_pc y sp ram prg = 0xDD5E) : footCheck_ram y sp ram prg 0xEB = bbOffset prg y := by
  have hb := headPart_eb y sp ram prg
  simp only [bbOffset]
  simp only [footCheck_pc, footCheck_ram, footCheck_c0, footCheck_c1, footCheck_c2, footCheck_c3, footCheck_c4, footCheck_c5, footCheck_c6, footCheck_c7, footCheck_c8, footCheck_c9, footCheck_c10, footCheck_c11, footCheck_c12, footCheck_c13, footCheck_c14, chkFoot_pc, chkFoot_ram, chkFoot_c0, chkFoot_c1, chkFoot_c2, chkFoot_c3, chkFoot_c4, chkFoot_c5, chkFoot_c6, chkFoot_c7, chkFoot_c8, chkFoot_c9, chkFoot_c10, chkFoot_c11, chkFoot_c12, chkFoot_c13, chkFoot_c14, chkFoot_c15, chkFoot_c16, chkFoot_c17, chkFoot_c18, chkFoot_c19, chkFoot_c20, chkFoot_c21, chkFoot_c22, chkFoot_c23, chkFoot_c24] at hpc ⊢
  sym_exec [hb, bne] at *
  all_goals
    fun_congr
    bv_decide (config := { enums := false })

/-! ## The `jsr` and the `rts` -/

def jsrBgc : List UInt8 := smbPrg% 0xB15A 3

/-- The RAM at `$DC64`: the return address `$B15C` pushed. -/
def pushB (ram : UInt16 → UInt8) : UInt16 → UInt8 :=
  fun i => bif i == 0x1F7 then 0xB1 else bif i == 0x1F6 then 0x5C else ram i

set_option linter.unusedVariables false in
theorem jsr_call (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xB15A) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hj : CodeAt prg 0x315A jsrBgc) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xB15A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xDC64, a', x', y', 0xF5, p'⟩, pushB ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  simp only [CodeAt, jsrBgc, UInt16.reduceAdd] at hj
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xB15A, a, x, y, 0xF7, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hj, hI] until 0xDC64
  all_goals
    intros
    clear hj
    subst hrun
    subst_vars
    call_finish [pushB]

set_option linter.unusedVariables false in
theorem rts_pre (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDC97) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5C97 = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDC97, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDC97, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

set_option linter.unusedVariables false in
theorem rts_imp (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDF8A) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5F8A = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDF8A, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDF8A, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

set_option linter.unusedVariables false in
theorem rts_side1 (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDD9B) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5D9B = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDD9B, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDD9B, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

set_option linter.unusedVariables false in
theorem rts_side2 (stop : UInt16) (hstop : ∀ a : UInt16, (a == 0xDE02) = true → a ≠ stop)
    (m : Nat) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (bad : Bool)
    (hr : prg 0x5E02 = 0x60) (h6 : ram 0x1F6 = 0x5C) (h7 : ram 0x1F7 = 0xB1) (hI : (p &&& 4 == 0) = false) :
    ∃ j a' x' y' p' c', ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDE02, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 =
      ((CPU.runTo stop (j + m)).run ⟨⟨0xB15D, a', x', y', 0xF7, p'⟩, ram, prg, c', bad⟩).2 ∧
      (p' &&& 4 == 0) = false := by
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 5)).run ⟨⟨0xDE02, a, x, y, 0xF5, p⟩, ram, prg, cyc, bad⟩).2 = f
  sym_run hrun [hr, h6, h7, hI] until 0xB15D
  all_goals
    intros
    subst hrun
    subst_vars
    call_finish []

end Smb.Sim.Bgc
