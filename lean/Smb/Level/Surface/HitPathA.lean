import Smb.Level.Surface.HitPathKit

/-! # The movement of a power-up, with `full` -/
namespace Smb.Level.Surface.Hits
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

theorem wide_grows : movesW 0xBC85 0xBCD2 (upto 1 127) = true := by native_decide
theorem wide_moves : movesW 0xBC85 0xBCD8 (upto 128 128) = true := by native_decide
theorem wide_high : [upto 6 122, upto 128 128].all (movesW 0xBCD2 0xBCD8) = true := by native_decide

end Smb.Level.Surface.Hits
