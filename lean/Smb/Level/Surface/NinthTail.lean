import Smb.Level.Surface.EightKit

/-! # The second half of a frame in `last`, for Mario on the pole, with `$45`, `$400` and `$700`: nothing there writes them -/
namespace Smb.Level.Surface.Eighth
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play Smb.Level Smb.Level.Surface Smb.Level.Surface.Halt

def lane3 : List UInt16 := [0x45, 0x400, 0x700]
theorem lane3_load : last.loadKeeps lane3 = true := by native_decide
def pageJ2 : Joint last := loadJointIn last last_limits (fun _ => True)
  (fun r _ => ⟨_, last_loads, pageCells_mem (UInt8.le_iff_toNat_le.2 (Nat.le_of_lt_succ (r 0x725).toNat_lt))⟩) (Area.loads last_loader) lane3 lane3_load
def modeL : Follow := { held := lane3 }
def tailL : List (Station last) := [(.opt, anyHit, modeL), (.opt, anyHit, modeL), (.opt, footJ, modeL), (.must, pageJ2, modeL)]

set_option maxRecDepth 100000 in
theorem tail_l4 : last.tripOk (tailHints ++ slide) none none modeL (cuts2 tailL) [elseB 4] [] = true := by native_decide

end Smb.Level.Surface.Eighth
