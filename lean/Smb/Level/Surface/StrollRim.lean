import Smb.Level.Surface.StrollSlip

/-!
# Sliding down the pole with the screen's left edge from `$B67` to `$B6A`

At pixel `$C59` he is then 239 to 242 pixels from the edge: `KeepOnscr` sets him back to the 239th, and there the pole takes hold of him again. So the tables are those of `StrollSlip`, with this screen.
-/
namespace Smb.Level.Surface.Home
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play

/-- This level's edges: from `$B67`, the first one with which he can take the pole, to `$B6A`. The right edge is 255 pixels further. -/
def rimScreen : Cells := [(0x71A, .set [0x0B]), (0x71B, .set [0x0C]), (0x71C, .set (ups 0x67 0x6A)), (0x71D, .set (ups 0x66 0x69))]
/-- The screen's left edge from `$B67` to `$C49`. -/
def slipScreens : List Cells := rimScreen :: broad

end Smb.Level.Surface.Home
