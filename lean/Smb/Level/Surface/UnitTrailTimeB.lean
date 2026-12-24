import Smb.Level.Surface.UnitSteerChecks
import Smb.Level.Surface.LateOwn

/-! # With the game timer's digits and `$09`: behind his collision -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

set_option maxRecDepth 100000 in
theorem time_back : late.tripOk steerR (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with x := .top, cells := sorted bodyC }])) none { held := all ++ 0x09 :: timeCells } []
    [{ extEntry 0xB15D 0xF7 with x := .top, cells := sorted backC }] [] = true := by native_decide

end Smb.Level.Surface.Steer
