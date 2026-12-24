import Smb.Level.Room.SideArea

/-!
# In normal control in the bonus room, status 0 stays 0

`statusRoom` is `keptRoom` with `$756 = 0`, and without the instruction that leaves the level: from normal control (`$0E = 8`) the check of a frame shows
that it is not reached. Nothing is said about his size or place.
-/
namespace Smb.Level.Room
open Smb.Bound.Sweep Smb.Level Smb.Goal Smb.Plan Smb.Hardware Smb.Sim Smb.Abs Smb.Mach Smb.Sum Smb.Level.Play

def statusRoom : Area := { keptRoom with G := paint keptRoom.G [(0x756, .set [0])], leaves := [] }

def inControl : Cells := [(0x0E, .set [8])]

set_option maxRecDepth 100000 in
theorem status_frame : statusRoom.frameOk (frameHints ++ "track e\n") inControl loading [] = true := by native_decide

set_option maxRecDepth 100000 in
theorem status_start : statusRoom.startOk (Smb.Level.Play.watched inControl loading) = true := by native_decide

end Smb.Level.Room
