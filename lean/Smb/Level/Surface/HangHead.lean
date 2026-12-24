import Smb.Level.Surface.StandRun
import Smb.Level.Surface.StrollClear

/-! # `StandHead` with the flag's height (`$D4`) and rows 0 to 7 of the columns 196 to 204: the checks -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- `scene`, the flag's height and the rows above the way. -/
def stage : List UInt16 := scene ++ 0xD4 :: Home.skyAt
/-- With the loader's count. -/
abbrev staged : List UInt16 := 0x73D :: stage

theorem stage_start : startL staged = true := by native_decide
theorem stage_gate : gateL staged = true := by native_decide
set_option maxRecDepth 100000 in
theorem stage_routine : routineL staged = true := by native_decide
set_option maxRecDepth 100000 in
theorem stage_back : late.tripOk steerR (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with x := .top, cells := sorted bodyC }])) none { held := all ++ staged } []
    [{ extEntry 0xB15D 0xF7 with x := .top, cells := sorted backC }] [] = true := by native_decide
theorem stage_heads : Heads staged where
  start := stage_start
  gate := stage_gate
  head := stage_routine
  clear := by
    have : (staged.all fun a => decide (a < 0x800) && !inRanges clockRanges a && a != 9) = true := by native_decide
    intro a ha; simpa [and_assoc] using List.all_eq_true.1 this a ha

end Smb.Level.Surface.Steer
