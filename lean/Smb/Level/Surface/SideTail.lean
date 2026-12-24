import Smb.Level.Surface.NinthTail

/-! # On the pole, from the enemies to the end of the frame, `$33` (where he looks) and `$B5` stay: the native check -/
namespace Smb.Level.Surface.Eighth
open Smb Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface Smb.Level.Surface.Halt

def looks : List UInt16 := [0x33, 0xB5]
theorem looks_load : last.loadKeeps looks = true := by native_decide
def pageL : Joint last := loadJointIn last last_limits (fun _ => True)
  (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) looks looks_load
def modeS : Follow := { held := looks }
def tailS : List (Station last) := [(.opt, anyHit, modeS), (.opt, anyHit, modeS), (.opt, footJ, modeS), (.must, pageL, modeS)]

set_option maxRecDepth 100000 in
theorem looks_table : last.tripOk (tailHints ++ slide) none none modeS (cuts2 tailS) [elseB 4] [] = true := by native_decide

end Smb.Level.Surface.Eighth
