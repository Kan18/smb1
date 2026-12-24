import Smb.Level.Surface.SmartKit

/-! # Hurt, and he moves: from the pause test to the enemies -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

theorem walk_moves : lullWalk.tripOk (headHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (walkKit.goes walkKit.stepJ Bed.heights)) [gateBox (stSmart 0)] [] = true := by native_decide
theorem soon_moves : lullSoon.tripOk (nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (soonKit.goes soonKit.stepJ Bed.heights)) [gateBox (stSmart 0)] [] = true := by native_decide
theorem last_moves : lullLast.tripOk (nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (lastKit.goes lastKit.stepJ Bed.heights)) [gateBox (stSmart 0)] [] = true := by native_decide

end Smb.Level.Surface.Rest
