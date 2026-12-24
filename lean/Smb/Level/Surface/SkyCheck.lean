import Smb.Level.Surface.UnitNineA

/-!
# Out of sight above the screen he stomps nobody: the check

`$3D0` has his offscreen bits, made behind his movement (`$B14F`). At `$F0` or more, all of him is above the screen and `CheckPlayerVertical` ends the test of his contact with an enemy.
So from the enemies to the end of the frame the stomp timer `$791` stays: one check in `last`, like that of `UnitNineA`, of about three and a half minutes. Nothing is asked of the enemies.
-/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- He is out of sight above the screen (or below it). -/
def hidC : Cells := [(0x3D0, bytes (0xF0 ≤ ·))]
theorem hid_keeps : last.loadKeeps [0x791] = true := by native_decide
/-- The loader, in `last`, where it asks for nothing. -/
def hidLoadJ : Joint last :=
  loadJointIn last last_limits (fun _ => True)
    (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) [0x791] hid_keeps
def hidM : Follow := { held := [0x791] }
def hidJs : List (Station last) := [(.must, hidLoadJ, hidM)]
def hidBox : Box := { extEntry 0xAEF6 0xF9 with x := .top, cells := sorted (hidC ++ nineC) }
def hidOk : Bool := last.tripOk (tailHints ++ slide ++ "\ntrack 3d0\ntrack 791\n") none none hidM (cuts2 hidJs) [hidBox] []
theorem hid_ok : hidOk = true := by native_decide

end Smb.Level.Surface.Steer
