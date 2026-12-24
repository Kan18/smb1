import Smb.Level.Surface.SoleLands

/-! # Down on the floor: his sides, from `$DD5E` to the return at `$B15D`. A wall may push him, and he may take hold of the pole; his height and `$1D` stay. -/
namespace Smb.Level.Surface.Falling
open Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level Smb.Level.Play Smb.Level.Surface

def sides : List (Station late) := [(.opt, pushJ, floorW), (.opt, poleJ, gripping)]
def sidesOk : Bool := late.tripOk runR (some (0xB15D, [{ extEntry 0xB15D 0xF7 with cells := sorted (homeC ++ bodyC) }])) none floorW (cuts2 sides)
    [{ extEntry 0xDD5E 0xF5 with cells := sorted sideC }] []
theorem sides_ok : sidesOk = true := by native_decide

end Smb.Level.Surface.Falling
