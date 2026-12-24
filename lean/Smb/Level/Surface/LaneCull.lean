import Smb.Data.ProofRom
import Smb.Routine.Common

/-!
# `OffscreenBoundsCheck` (`$D67A` to `$D6D5`) for a goomba, on the right

As `Sim/EnemyCullSurvivor.lean`, which says it of the left side. Behind it the slot is empty, or its goomba is less than 73 pixels right of the screen's right edge (72 and the carry of the subtraction in
front), or in state 5, which is not erased. Asked for: the screen's right edge belongs to the left one, which is 73 or more and far from the end of the 16 bits.
-/
namespace Smb.Level.Surface.Lanes
open Smb.Routine

/-- `EraseEnemyObject`, `$C998`–`$C9AF`. -/
def eraseBytes : List UInt8 :=
  smbPrg% 0xC998 24

/-- `$D67A`–`$D6D4`. -/
def cullBytes : List UInt8 :=
  smbPrg% 0xD67A 91


def rightOkB (ram : UInt16 → UInt8) (x : UInt8) : Bool :=
  (ram ((0x6E + x).toUInt16 &&& 0x7FF)).toUInt32 * 256 + (ram ((0x87 + x).toUInt16 &&& 0x7FF)).toUInt32 < (ram 0x71B).toUInt32 * 256 + (ram 0x71D).toUInt32 + 73

def CullOut (x : UInt8) (ram : UInt16 → UInt8) (t : Plain) : Prop :=
  t.regs.pc = 0xD6D5 ∧ t.bad = false ∧ (t.ram ((0x0F + x).toUInt16 &&& 0x7FF) = 0 ∨ rightOkB t.ram x = true ∨ t.ram ((0x1E + x).toUInt16 &&& 0x7FF) = 5)

set_option linter.unusedVariables false

set_option maxHeartbeats 40000000 in
theorem right_reach (stop : UInt16)
    (hstop : ∀ a : UInt16, (0xC998 ≤ a && a ≤ 0xC9AF || 0xD67A ≤ a && a ≤ 0xD6D4) = true → a ≠ stop)
    (m : Nat) (a x y sp p : UInt8) (ram prg : UInt16 → UInt8) (cyc : UInt64)
    (hecode : CodeAt prg 0x4998 eraseBytes) (hcode : CodeAt prg 0x567A cullBytes) (hI : (p &&& 4 == 0) = false) (hx : x < 5)
    (hid : ram ((0x16 + x).toUInt16 &&& 0x7FF) = 6) (hsp : 0x40 ≤ sp) (hpage : ram 0x71A < 0x40)
    (hedge : 73 ≤ (ram 0x71A).toUInt16 * 256 + (ram 0x71C).toUInt16)
    (hright : (ram 0x71B).toUInt16 * 256 + (ram 0x71D).toUInt16 = (ram 0x71A).toUInt16 * 256 + (ram 0x71C).toUInt16 + 255) :
    ∃ j t, ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xD67A, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 =
      ((CPU.runTo stop (j + m)).run t).2 ∧ CullOut x ram t := by
  simp only [CodeAt, cullBytes, UInt16.reduceAdd] at hcode
  simp only [CodeAt, eraseBytes, UInt16.reduceAdd] at hecode
  generalize hrun : ((CPU.runTo (σ := Plain) stop (m + 60)).run ⟨⟨0xD67A, a, x, y, sp, p⟩, ram, prg, cyc, false⟩).2 = f
  sym_run hrun [hcode, hecode, hid, hx, hsp, hI] until 54997
  all_goals
    intros
    clear hcode hecode
    subst hrun
    reach_finish_all [CullOut, rightOkB, hid]

#print axioms right_reach
end Smb.Level.Surface.Lanes
