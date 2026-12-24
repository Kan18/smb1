import Smb.Level.Surface.SmartKit

/-! # Hurt, and his size changes: from the pause test to the enemies. He does not move, but a jump may begin on the floor -/
namespace Smb.Level.Surface.Rest
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Bed Stride

/-- He is above the screen, or on it above the floor, or he stands on it. -/
def firmC : Cells := [(0xB5, .set [1]), (0xCE, .set [0xB0])]
def stands : List Cells := [skyC, aboveC, firmC]

theorem walk_sizes : lullWalk.tripOk (headHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (walkKit.goes walkKit.stayJ stands)) [gateBox (stSmart 1)] [] = true := by native_decide
theorem soon_sizes : lullSoon.tripOk (nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (soonKit.goes soonKit.stayJ stands)) [gateBox (stSmart 1)] [] = true := by native_decide
theorem last_sizes : lullLast.tripOk (nearHints ++ bedHints ++ Map.calmHints ++ Open.columnHints) (some (0xAEF6, lastSmart)) none poised (cuts2 (lastKit.goes lastKit.stayJ stands)) [gateBox (stSmart 1)] [] = true := by native_decide

end Smb.Level.Surface.Rest
