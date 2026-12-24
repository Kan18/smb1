import Smb.Level.Surface.FootKeep
import Smb.Level.Surface.CastleWay

/-! # The first half of a frame of normal control, with the way to the castle, the loader's cells and the bounces of the blocks: the checks -/
namespace Smb.Level.Surface.Steer
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

/-- What `Home.World` reads, but for `$73D`, which the scroll raises, and his pixel. -/
def scene : List UInt16 := [0x26, 0x27, 0x3EC, 0x3ED] ++ Home.loaderCells ++ Home.way.map (·.1)

theorem scene_start : startL (0x73D :: scene) = true := by native_decide
theorem scene_gate : gateL (0x73D :: scene) = true := by native_decide
set_option maxRecDepth 100000 in
theorem scene_routine : routineL (0x73D :: scene) = true := by native_decide
theorem scene_out : outL scene = true := by native_decide
set_option maxRecDepth 100000 in
theorem scene_back : late.tripOk steerR (some (0xAEF6, [{ extEntry 0xAEF6 0xF9 with x := .top, cells := sorted bodyC }])) none { held := all ++ 0x73D :: scene } []
    [{ extEntry 0xB15D 0xF7 with x := .top, cells := sorted backC }] [] = true := by native_decide

end Smb.Level.Surface.Steer
