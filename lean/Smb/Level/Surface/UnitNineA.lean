import Smb.Level.Surface.LateOwnTail

/-!
# `$09` stays from the enemies to the end of the frame, while he is under control

One check in `last`, of about three minutes.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem nine_keeps : last.loadKeeps [0x09] = true := by native_decide
/-- The loader, in `last`, where it asks for nothing. -/
def nineLoadJ : Joint last :=
  loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) [0x09] nine_keeps
def nineM : Follow := { held := [0x09] }
def nineJs : List (Station last) := [(.must, nineLoadJ, nineM)]
def nineC : Cells := [(0x0E, .set [8])] ++ bodyC
def nineOk : Bool := last.tripOk (tailHints ++ slide) none none nineM (cuts2 nineJs) [{ extEntry 0xAEF6 0xF9 with x := .top, cells := sorted nineC }] []
theorem nine_ok : nineOk = true := by native_decide

end Smb.Level.Surface.Steer
