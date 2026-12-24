import Smb.Bound.SweepArea
import Smb.Level.Play.EarlyData

/-!
# Opening pose and an entrance to the existing area model

The recorded run suggests these bytes. They are not hypotheses of the
clock proof: a certificate must cover the *entire control subfrontier*.
Put exact values in the layout only when the next leg needs them.
-/
namespace Smb.Bound.Sweep
open Smb.Abs Smb.Level.Play

def openingLayout : Layout := [
  (0x770,1), (0x772,3), (0x0E,8), (0x75F,0), (0x75C,0),
  (0x06D,0), (0x086,40), (0x400,0), (0x1D,0),
  (0x71A,0), (0x71C,0), (0x71B,0), (0x71D,0xFF), (0x3A1,0),
  (0x057,0), (0x700,0), (0x703,0), (0x705,0), (0x33,1), (0x45,0),
  (0x09F,0), (0x433,0), (0x70A,0x28), (0x70B,0),
  (0x72C,0x0A), (0x725,1), (0x726,8), (0x71F,0), (0x73D,0)]

def terrainLayout : Layout := [
  (0x490,0xFF), (0x74E,1), (0x782,0), (0xB5,1), (0xCE,0xB0),
  (0x754,1), (0x756,0)]

def pose (s : Node) : Bool := exactly s openingLayout && exactly s terrainLayout

/-- Parse the existing gameplay table once per evaluation, not once
per input history. Definitionally the same as `areaTest earlyText`. -/
def earlyDoor : AreaDoor := door earlyText

def enters (s : Node) : Bool := pose s && earlyDoor.check s

end Smb.Bound.Sweep
