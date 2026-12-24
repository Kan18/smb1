import Smb.Data.ProofRom
import Smb.Routine.PlayerAux
import Smb.Routine.EnemyPlace

/-! # His place on the screen and his box, `$B152` to `$B15A`, on the plain machine -/
namespace Smb.Routine.EnemyBox
open Smb.Routine Smb.Symbolic Smb.Plain
set_option linter.unusedVariables false

def hisCalls : List UInt8 := smbPrg% 0xB152 8
def hisRun (s : Plain) : Plain := ((CPU.runTo (σ := Plain) 0xB15A 120).run s).2

/-- The box's left and right edge, for the widths 2, 14 (small) or 3, 13 (big). -/
def HisAt (ram : UInt16 → UInt8) (f : Plain) : Prop :=
  f.regs.pc = 0xB15A ∧ f.bad = false ∧ (f.ram 0x4AC = ram 0x86 - ram 0x71C + 2 ∧ f.ram 0x4AE = ram 0x86 - ram 0x71C + 14 ∨
    f.ram 0x4AC = ram 0x86 - ram 0x71C + 3 ∧ f.ram 0x4AE = ram 0x86 - ram 0x71C + 13)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem his_run (v : UInt8) (hv : v = 0 ∨ v = 1 ∨ v = 2) (a x y p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64) (h1 : CodeAt prg 0x3152 hisCalls)
    (h2 : CodeAt prg 0x712A relativePlayerPositionCode) (h3 : CodeAt prg 0x7142 relWOfsCode) (h4 : CodeAt prg 0x7171 getObjRelativePositionCode)
    (h5 : CodeAt prg 0x629C boundingBoxCoreCode) (h6 : CodeAt prg 0x61FD boxData) (hI : (p &&& 4 == 0) = false) (hb : ram 0x499 = v) :
    HisAt ram (hisRun ⟨⟨0xB152, a, x, y, 0xF7, p⟩, ram, prg, cyc, false⟩) := by
  simp only [CodeAt, hisCalls, UInt16.reduceAdd] at h1
  simp only [CodeAt, relativePlayerPositionCode, UInt16.reduceAdd] at h2
  simp only [CodeAt, relWOfsCode, UInt16.reduceAdd] at h3
  simp only [CodeAt, getObjRelativePositionCode, UInt16.reduceAdd] at h4
  simp only [CodeAt, boundingBoxCoreCode, UInt16.reduceAdd] at h5
  simp only [CodeAt, boxData, UInt16.reduceAdd] at h6
  rcases hv with rfl | rfl | rfl
  all_goals
    generalize hr : hisRun ⟨⟨0xB152, a, x, y, 0xF7, p⟩, ram, prg, cyc, false⟩ = f
    unfold hisRun at hr
    sym_run hr [h1, h2, h3, h4, h5, h6, hI, hb]
    all_goals
      intros
      clear h1 h2 h3 h4 h5 h6 hI
      subst_vars
      refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
      simp only [show (134 : UInt16) = 0x86 from rfl, show (1820 : UInt16) = 0x71C from rfl]
      first
        | (refine .inl ⟨?_, ?_⟩ <;> (try sym_exec []) <;> bv_decide (config := { enums := false }))
        | (refine .inr ⟨?_, ?_⟩ <;> (try sym_exec []) <;> bv_decide (config := { enums := false }))

#print axioms his_run
end Smb.Routine.EnemyBox
