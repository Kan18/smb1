import Smb.Data.ProofRom
import Smb.Sim.SideClimbGate

/-! Adapted from old Routine/FlagPoleClose.putOnVine_reach_face.
Here the entire RAM is specified, including the zero-column page update. -/
namespace Smb.Sim.SideClimb
open Smb Smb.Routine Smb.Symbolic Smb.Routine.FlagTally Smb.Routine.BonusGiveCoin
open Smb.Routine.BonusSideBG
set_option linter.unusedVariables false
/-- `$DE25`–`$DE28`: `ClimbXPosAdder` (`-7`, `+7`) and `ClimbPLocAdder` (`-1`, `0`), indexed by facing − 1. -/
def climbAdderData : List UInt8 := smbPrg% 0xDE25 4

/-- `$DE88`–`$DEBC`: `PutPlayerOnVine`. -/
def putOnVineCode : List UInt8 :=
  smbPrg% 0xDE88 53


def snap (col : UInt8) (r : UInt16 → UInt8) (i : UInt16) : UInt8 :=
  let face := bif r 0x86 - r 0x71C < 16 then 2 else r 0x33
  bif i == 0x1D then 3
  else bif i == 0x57 || i == 0x705 then 0
  else bif i == 0x33 then face
  else bif i == 0x86 then (col <<< 4) + (bif face == 1 then 0xF9 else 7)
  else bif i == 0x6D && col == 0 then r 0x71B + (bif face == 1 then 0xFF else 0)
  else r i

def Snapped (sp : UInt8) (ram prg : UInt16 → UInt8) (t : Plain) : Prop :=
  Frame sp prg t ∧ t.regs.pc = 0xDEBC ∧ ∀ i, t.ram i = snap (ram 6) ram i

set_option maxHeartbeats 40000000 in
theorem putOnVine (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xDE88 ≤ a && a ≤ 0xDEBC) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hcode : CodeAt prg 0x5E88 putOnVineCode) (htab : CodeAt prg 0x5E25 climbAdderData)
    (hI : (p &&& 4 == 0) = false) (hf : ram 0x33 = 1 ∨ ram 0x33 = 2) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE88, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ Snapped sp ram prg t := by
  simp only [CodeAt, putOnVineCode, climbAdderData, UInt16.reduceAdd] at hcode htab
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 30)).run ⟨⟨0xDE88, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  rcases hf with hf | hf
  all_goals
    sym_run hrun [hcode, htab, hI, hf] until 57020
    all_goals
      intros
      clear hcode htab
      subst hrun
      call_fuel
      refine ⟨_,rfl,⟨?_,?_,?_,?_⟩,?_,fun i => ?_⟩
      all_goals first | rfl | assumption | (simp only [snap,hf]; fun_congr; bv_decide (config := { enums := false }))
#print axioms putOnVine
end Smb.Sim.SideClimb
