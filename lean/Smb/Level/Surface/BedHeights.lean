import Smb.Level.Surface.MapHeadHints
import Smb.Level.Surface.MapHints

/-!
# What a frame in `bedWalk` and `bedNear` is given about his height behind his routine

He is above the screen, or on it above the floor, or at most 4 pixels in the floor and not on the way up. So his head never hits row 11, which has a tile that can be hit.
-/
namespace Smb.Level.Surface.Bed
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Stride

def skyC : Cells := [(0xB5, .set [0, 0xFF])]
def aboveC : Cells := [(0xB5, .set [1]), (0xCE, bytes (· < 0xB0))]
def sunkC : Cells := [(0xB5, .set [1]), (0xCE, .set [0xB0, 0xB1, 0xB2, 0xB3, 0xB4]), (0x9F, bytes (· < 0x80))]
def heights : List Cells := [skyC, aboveC, sunkC]

/-- For the heads: his height is followed to the store at `$BD4B`. -/
def bedHints : String := "\ntrack ce\ntrack b5\ntrack 9f\n" ++ Map.rowHints ++ "splitcb 9f dccb dcf5 1 80\nsplitcb 9f dcc4 dcf6 80\n"

end Smb.Level.Surface.Bed
